"""Independent small-case tests: true characters (Murnaghan-Nakayama), all identities and lemmas."""
import itertools, sys
from functools import lru_cache
from fractions import Fraction
from math import comb, prod
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for a in range(1,min(n,m)+1):
        for r in parts(n-a,a): yield (a,)+r      # increasing lex order
def conj(l): return tuple(sum(1 for a in l if a>i) for i in range(l[0])) if l else ()
@lru_cache(None)
def chi(lam,nu):
    if not nu: return 1
    r=nu[0]; k=len(lam); beta=[lam[i]+k-1-i for i in range(k)]; s=set(beta); t=0
    for b in beta:
        if b-r>=0 and b-r not in s:
            leg=sum(1 for c in beta if b-r<c<b)
            nb=sorted((s-{b})|{b-r},reverse=True)
            nl=tuple(x for x in (nb[i]-(k-1-i) for i in range(k)) if x>0)
            t+=(-1)**leg*chi(nl,nu[1:])
    return t
def mult(nu):
    d={}
    for a in nu: d[a]=d.get(a,0)+1
    return d
def skewchi(al,i,rho): # chi^{al/1^i}(rho): via Pieri inverse: s_{al/1^i}=sum of s_beta, al/beta vertical strip size i
    n=sum(al); tot=0
    if i==0: return chi(al,rho) if n else 1
    L=len(al)
    for rows in itertools.combinations(range(L),i):
        b=[al[j]-(j in rows) for j in range(L)]
        if all(b[j]>=b[j+1] for j in range(L-1)):
            b=tuple(x for x in b if x); tot+=chi(b,rho)
    return tot
# series
def Cser(k,N):
    c=[1]+[0]*N
    for d in range(1,k+1):
        e=1 if d%2 else -1
        for m in range(d,N+1): c[m]+=e*c[m-d]
    return c
def mul1mx(c,d): return [c[i]-(c[i-d] if i>=d else 0) for i in range(len(c))]
def w(c):
    o=[0]*len(c); s=0
    for i in range(len(c)): o[i]=s; s+=c[i]
    return o
def wj(c,j):
    for _ in range(j): c=w(c)
    return c
def Q(v,N,CC):
    if not v: return CC[1][:]
    d=v[0]; t=v.count(d); r=Q(v[t:],N,CC); e=1 if d%2 else -1; o=[0]*(N+1)
    for i in range(t):
        for m in range(d*i,N+1): o[m]+=e**i*CC[d-1][m-d*i]
    for m in range(d*t,N+1): o[m]+=e**t*r[m-d*t]
    return o
if __name__=="__main__":
    # 1. expansion vs true characters, T_rho removal bound etc
    for n in range(4,13):
        P=list(parts(n))
        for kap in range(2,min(5,n-1)+1):
            for al in parts(kap):
                if n-kap<al[0]: continue
                lam=conj((n-kap,)+al)
                for nu in P:
                    m=mult(nu); ev=(-1)**(n-len(nu)); s=0
                    for i in range(len(al)+1):
                        for rho in parts(kap-i):
                            s+=(-1)**i*skewchi(al,i,tuple(rho))*prod(comb(m.get(d,0),c) for d,c in mult(rho).items())
                    assert ev*s==chi(lam,nu),(lam,nu)
    print("expansion ok n<=12, kappa<=5")
    N=70; CC=[Cser(k,N) for k in range(N+2)]
    ge=lambda a:min(a)>=0
    for L in range(3,N,2):
        a=[CC[L][i]-(CC[L-2][i-2] if i>=2 else 0) for i in range(N+1)]; a[2]+=1; assert ge(a)
        for k in range(1,L,2):
            b=w([CC[L][i]-(CC[k][i-1] if i else 0) for i in range(N+1)]); assert ge(b)
    cnt=0
    for sz in range(0,21):
        for v in parts(sz):
            if 1 in v: continue
            q=Q(v,N,CC); assert ge(q)
            R=v[0] if v else 1; L=R if R%2 else R-1
            if R%2==0: assert all(q[i]<=CC[L][i] for i in range(N+1))
            for r in range(L,min(N,L+9),2):
                if R<=r:
                    assert all(q[i]<=CC[r][i+r+1] for i in range(N-r)); 
                    assert ge(wj([CC[r][i]-(q[i-1] if i else 0) for i in range(N+1)],2))
            if L>=3:
                d=mul1mx(CC[L],L); assert ge(wj([q[i]-d[i] for i in range(N+1)],2))
            h1=w(q); m1=w(CC[L]); assert all(h1[i]<=2*m1[i+1] for i in range(N)); cnt+=1
    print("comparison lemmas ok",cnt)
    # growth
    for k in range(1,60):
        for B in [CC[k]]+([mul1mx(CC[k],k+1)] if k%2 else [])+([mul1mx(CC[k],k+2)] if k%2==0 else []):
            assert ge(B)
            a=[wj(B,j) for j in range(9)]; om=(k+1)//2
            for j in range(1,7):
                for m in range(1,N+1):
                    assert (m-j)*a[j][m]<=(j+1)*a[j+1][m]+a[j+2][m]
                    assert (m-j)*a[j][m]<=(j+om)*a[j+1][m]
                    assert j*a[j+1][m]**2<=a[j][m]*((j+1)*a[j+2][m]+a[j+1][m])
    print("growth ok")
    # T_rho bounds
    for n in range(2,19):
        P=list(parts(n)); 
        for sz in range(0,7):
            for rho in parts(sz):
                c=mult(rho); c1=c.get(1,0); l=len(rho); beta=prod(Fraction(1,d**e) for d,e in c.items())
                S=0
                for mu in P:
                    mm=mult(mu); S+=(-1)**(n-len(mu))*prod(comb(mm.get(d,0),e) for d,e in c.items())
                    R=mu[0]; L=R if R%2 else max(R-1,1)
                    if c1>=2: bd=beta*wj(CC[L],l)[n+1]
                    elif c1==1: bd=2*beta*wj(CC[L],l)[n+2]
                    else: bd=2*beta*wj(CC[L],l+1)[n+3]
                    assert abs(S)<=bd,(mu,rho,S,bd)
                    if R<=2 and all(d<=2 for d in c): assert abs(S)<=Fraction(comb(n,l),2**c.get(2,0))
    print("T_rho bounds ok")
