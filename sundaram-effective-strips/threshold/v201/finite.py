"""Exact finite verification for kappa = 2,3,4 (integers only, standard library only).
For each alpha |- kappa and each n <= N: exact min over ALL mu |- n of
   Phi(mu) = sum_{nu<=mu} eps(nu) p_alpha(nu),
where p_alpha is the character polynomial of (n-kappa,alpha); Phi = S_{(n-kappa,alpha)'} when n >= kappa+alpha_1.
usage: finite.py kappa N"""
import sys, time
from math import comb, prod
from tests import parts, mult, skewchi
def poly(al):
    k=sum(al); T={}
    for i in range(len(al)+1):
        for rho in parts(k-i):
            c=(-1)**i*skewchi(al,i,tuple(rho))
            if c:
                d=mult(rho); key=tuple(d.get(j,0) for j in range(1,k+1)); T[key]=T.get(key,0)+c
    return [(k_,c) for k_,c in T.items() if c]
def base(al,N):
    """min, max, total of running sums over partitions with parts <= kappa, in increasing order."""
    k=sum(al); T=poly(al); lo=[0]*(N+1); hi=[0]*(N+1); tot=[0]*(N+1)
    # group polynomial by exponents of parts >=2 : p = sum_j  a_j(m_2..m_k) C(m_1,j)
    def rec(d,rem,m,st):       # choose multiplicity of part d (descending parts, ascending mult)
        if d==1:
            m1=rem; v=0
            for key,c in T:
                x=c*comb(m1,key[0])
                for j in range(1,k):
                    if key[j]: x*=comb(m[j],key[j])
                v+=x
            sg=-1 if sum(m[j] for j in range(1,k,2))%2 else 1   # even parts 2,4,.. carry the sign
            st[0]+=sg*v
            if st[1] is None or st[0]<st[1]: st[1]=st[0]
            if st[2] is None or st[0]>st[2]: st[2]=st[0]
            return
        for t in range(rem//d+1):
            m[d-1]=t; rec(d-1,rem-d*t,m,st)
        m[d-1]=0
    for n in range(N+1):
        st=[0,None,None]; rec(k,n,[0]*k,st); lo[n],hi[n],tot[n]=st[1],st[2],st[0]
    return lo,hi,tot
def run(al,N,basefn=base):
    k=sum(al); t0=time.time(); lo,hi,K=basefn(al,N); d2={}
    for a in range(k+1,N+1):
        if a%2:
            if k==2:      # auxiliary series G C_{L-1}(1-x^{L+1}), L=a
                for m in range(N+1):
                    v=K[m]-(K[m-a-1] if m>a else 0)
                    if m not in d2 or v<d2[m]: d2[m]=v
            for m in range(a,N+1):
                x=K[m]+lo[m-a]; y=K[m]+hi[m-a]
                if x<lo[m]: lo[m]=x
                if y>hi[m]: hi[m]=y
            for m in range(a,N+1): K[m]+=K[m-a]
        else:
            for m in range(a,N+1):
                x=K[m]-hi[m-a]; y=K[m]-lo[m-a]
                if x<lo[m]: lo[m]=x
                if y>hi[m]: hi[m]=y
            for m in range(a,N+1): K[m]-=K[m-a]
    s=k+al[0]; good=all(lo[n]>0 for n in range(s,N+1))
    print("alpha",al,"n",s,"..",N,"positive:",good,"min at first n:",lo[s:s+12],"extended small n:",lo[:s],"t=%.0fs"%(time.time()-t0),flush=True)
    if k==2: print("   aux series: negative values",{m:v for m,v in d2.items() if v<0},"min for m>=4:",min(v for m,v in d2.items() if m>=4),flush=True)
    return lo
if __name__=="__main__":
    k,N=int(sys.argv[1]),int(sys.argv[2])
    for al in parts(k): run(al,N)
