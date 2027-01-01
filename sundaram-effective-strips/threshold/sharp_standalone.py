"""Sharp unsigned long-row certificates. Run with Python 3.10 or newer. No external dependencies."""
from math import comb,prod,factorial
from itertools import combinations
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Run without -O. The certificate uses assertions.")

@lru_cache(None)
def parts(n,cap=None):
    if not n:return ((),)
    return tuple((a,)+tail for a in range(1,min(n,cap or n)+1)
                 for tail in parts(n-a,a))

# Murnaghan-Nakayama in beta numbers. Move one bead to the left by nu[0].
@lru_cache(None)
def chi(lam,nu):
    if not nu:return int(not lam)
    beads=tuple(a+i for i,a in enumerate(lam[::-1]))
    value=0
    for i,b in enumerate(beads):
        z=b-nu[0]
        if z<0 or z in beads:continue
        new=sorted(beads[:i]+beads[i+1:]+(z,))
        tail=tuple(v-j for j,v in enumerate(new) if v>j)[::-1]
        value+=(-1)**sum(z<x<b for x in beads)*chi(tail,nu[1:])
    return value

# Albayrak v2.0.1, Lemma 2.1. Vertical strips from Pieri give the skew
# character coefficients. Work with unsigned rows, with no sign twist.
@lru_cache(None)
def poly(alpha):
    k=sum(alpha); result=[]
    for i in range(len(alpha)+1):
        smaller=[]
        for rows in combinations(range(len(alpha)),i):
            beta=tuple(v-(j in rows) for j,v in enumerate(alpha))
            if beta==tuple(sorted(beta,reverse=True)):
                smaller.append(tuple(x for x in beta if x))
        for rho in parts(k-i):
            c=(-1)**i*sum(chi(beta,rho) for beta in smaller)
            if c:result.append((tuple(rho.count(j) for j in range(1,k+1)),c))
    return result

def dimension(lam):
    return factorial(sum(lam))//prod(a-j+sum(x>j for x in lam[i+1:]) for i,a in enumerate(lam) for j in range(a))
@lru_cache(None)
def partitions(n):return list(parts(n))
def exact(alpha,n):
    lam=(n-sum(alpha),)+alpha
    v=0;mn=float("inf")
    for i,nu in enumerate(partitions(n)):
        v+=chi(lam,nu)
        if i==0: assert v==dimension(lam)
        elif v<mn: mn=v; witness=nu
    return mn,witness
def envelope(alpha,M):
    # A term is indexed by the exponents d1,d2,... in the binomial basis.
    # For parts >=3 use zero for positive contributions and maximal
    # multiplicities allowed by the residual mass for negative contributions.
    terms=poly(alpha)
    lo=[];tot=[];gap=[];first=[]
    for r in range(M+1):
        H={}
        for key,c in terms:
            if any(key[2:]):
                if c>=0:continue
                coef=c*prod(comb((M-r)//d,i) for d,i in enumerate(key[2:],3) if i)
                if coef:H[key[:2]]=H.get(key[:2],0)+coef
        A=[(key[0],key[1],c) for key,c in terms if not any(key[2:])]
        s=t=0;mn=after=float("inf")
        for b in range(r//2+1):
            a=r-2*b
            t+=sum(c*comb(a,i)*comb(b,j) for i,j,c in A)
            s+=sum(c*comb(a,i)*comb(b,j) for (i,j),c in H.items())
            if b:after=min(after,t)
            mn=min(mn,t+s)
        first.append(after);gap.append(-s);lo.append(mn);tot.append(t+s)
    # The prefix beginning with parts 1,2 is exact. Bound all later blocks.
    later=[float("inf")]*len(lo)
    for d in range(3,M+1):
        for m in range(d,M+1):
            val=tot[m]+lo[m-d]
            if val<later[m]:later[m]=val
            if val<lo[m]:lo[m]=val
            tot[m]+=tot[m-d]
    return [min(x,y+z) for x,y,z in zip(first,later,gap)]
if __name__=='__main__':
    count=0
    for k in range(2,9):
        worst=0;exceptions=0
        for al in parts(k):
            start=k+al[0]; exact_until=19
            for l,h in ((20,24),(25,29),(30,32),(33,38),(39,50),(51,70),(71,100),(101,199)):
                lo=envelope(al,h)
                for n in range(l,h+1):
                    if lo[n]<=dimension((n-k,)+al):
                        exact_until=max(exact_until,n)
            assert exact_until<=40,(al,exact_until)
            for n in range(start,exact_until+1):
                mn,mu=exact(al,n);dim=dimension((n-k,)+al)
                assert mn>=0
                if mn<=dim:
                    exceptions+=1; worst=max(worst,n)
                    if n>=2*k+2: print('boundary',k,al,n,dim,mn,mu,flush=True)
            count+=200-start
            chi.cache_clear()
        assert worst==2*k+2
        print('k',k,'exceptions',exceptions,'last n',worst,'count',count,flush=True)
