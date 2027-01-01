"""Direct exact sign-space checks by two-box Pieri branching at active t.

No transposition ratios are used to compute sign-space dimensions.
For conjugate shapes sign multiplicities reverse, so checking both all
patterns for one shape covers its conjugate as well.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial, prod, comb

@lru_cache(None)
def dim(lam):
    # Weyl determinant form of the hook-length formula.
    coords=[a+len(lam)-1-i for i,a in enumerate(lam)]
    return factorial(sum(lam))*prod(x-y for i,x in enumerate(coords) for y in coords[i+1:])//prod(factorial(t) for t in coords)

@lru_cache(None)
def restrict(lam,negative):
    children=[]
    for i,j in combinations_with_replacement(range(len(lam)),2):
        if (negative and i==j) or (not negative and i!=j and lam[i]==lam[j]):continue
        z=list(lam)
        z[i]-=1
        z[j]-=1
        if z[-1]<0 or any(v<w for v,w in zip(z,z[1:])):continue
        children.append(tuple(v for v in z if v))
    return children

@lru_cache(None)
def sign_dim(lam,t,negative):
    if t==0:return dim(lam)
    # Any one placement of the minus signs determines the exact multiplicity.
    return sum(sign_dim(child,t-1,max(0,negative-1)) for child in restrict(lam,negative>0))

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    tested=0
    for n in [250,251,499,500,999,1000,1999,2000,3000]:
        T=n//250
        r=7*n//8
        k=n-r
        shapes=[(r,k),(r,k-1,1),(r,k//2+k%2,k//2),(n//2+n%2,n//2),
                (n//3+n%3,n//3,n//3)]
        highest=0.
        for lam in shapes:
            for t in range(1,T+1):
                ds=[sign_dim(lam,t,j) for j in range(t+1)]
                assert sum(comb(t,j)*d for j,d in enumerate(ds))==dim(lam)
                for d in ds:
                    tested+=1
                    assert d*1000**t<=dim(lam)*897**t
                    highest=max(highest,(d/dim(lam))**(1/t))
        print('n',n,'t_max',T,'largest root',round(highest,10),flush=True)
    print('PASS sign multiplicities',tested)
