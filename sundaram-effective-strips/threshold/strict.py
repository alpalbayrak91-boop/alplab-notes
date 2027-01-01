"""Integral lower certificates for the unsigned long-row prefixes, k=2,3,4.
Usage python3 -B strict.py v201
Dependency on finite.py only for the character polynomials; no numerical libraries.
"""
import sys
from math import comb
sys.path.insert(0,sys.argv[1])
from finite import poly, parts
def extend(lo,total,dmin):
    # New block is all partitions with a first part d. Ascending m because
    # remaining partition can itself start with d.
    for d in range(dmin,len(lo)):
        for m in range(d,len(lo)):
            val=total[m]+lo[m-d]
            if val<lo[m]:lo[m]=val
            total[m]+=total[m-d]
    return lo
def form(alpha):
    # Substitute exact multiplicities for cycles 1,2, and a lower envelope
    # on contributions affine in m3 and m4, valid independently for each term.
    def expr(key,c):
        k=key+(0,)*(4-len(key))
        assert k[2]+k[3]<=1
        factor=[str(c)]+[f'b{d}_{v}' for d,v in enumerate(k[:2],1) if v]
        if k[2] or k[3]: return 'min(0,'+'*'.join(factor)+('*m3)' if k[2] else '*m4)')
        return '*'.join(factor)
    eq='+'.join(expr(key,c) for key,c in poly(alpha))
    # All expression tokens are generated only from small integer coefficients.
    return eval('lambda b1_1,b1_2,b1_3,b1_4,b2_1,b2_2,m3,m4:'+eq,{'min':min,'__builtins__':{}})
def exact(alpha,M):
    f=form(alpha)
    terms=poly(alpha)
    lo=[];total=[]
    for m in range(M+1):
        s=0;mn=10**100
        for d in range(m//4+1):
            for c in range((m-4*d)//3+1):
                for b in range((m-4*d-3*c)//2+1):
                    a=m-4*d-3*c-2*b
                    val=0
                    for key,t in terms:
                        for x,e in zip([a,b,c,d],key): t*=comb(x,e)
                        val+=t
                    s+=val
                    if a<m:mn=min(mn,s)
        lo.append(mn);total.append(s)
    # For a tail resting under the largest part, all suffixes count.
    first=[f(n,comb(n,2),comb(n,3),comb(n,4),0,0,0,0) for n in range(M+1)]
    for d in range(5,M+1):
        for m in range(d,M+1):
            lo[m]=min(lo[m],total[m]+min(first[m-d],lo[m-d]))
            total[m]+=total[m-d]
    return lo,first
def envelope(alpha,M):
    f=form(alpha)
    C=[(a,comb(a,2),comb(a,3),comb(a,4)) for a in range(M+1)]
    lo=[];total=[];actualmin=[];offset=[];dimensions=[]
    for r in range(M+1):
        m3=(M-r)//3;m4=(M-r)//4
        mn=10**100;s=0;ex=0;exmin=10**100
        for b in range(r//2+1):
            a,a2,a3,a4=C[r-2*b]
            s+=f(a,a2,a3,a4,b,C[b][1],m3,m4)
            ex+=f(a,a2,a3,a4,b,C[b][1],0,0)
            if b==0: dimensions.append(ex)
            if b>0 and ex<exmin: exmin=ex
            if s<mn: mn=s
        lo.append(mn);total.append(s)
        actualmin.append(exmin);offset.append(ex-s)
    rest=[10**100]*len(lo)
    for d in range(3,len(lo)):
        for m in range(d,len(lo)):
            val=total[m]+lo[m-d]
            if val<rest[m]:rest[m]=val
            if val<lo[m]:lo[m]=val
            total[m]+=total[m-d]
    # Every prefix beyond the first block (parts 1,2 only) contains all
    # of that block, so restore the exact shortfall of its lower bound.
    corrected=[min(x,y+z) for x,y,z in zip(actualmin,rest,offset)]
    for n in range(M//2+1,M+1):
        assert corrected[n]>dimensions[n],(n,corrected[n],dimensions[n])
    return corrected
if __name__=='__main__':
    ncases=0
    for k in range(2,5):
        for al in parts(k):
            start=k+al[0]; small,first=exact(al,40)
            assert all(v>=0 for v in small[start:])
            print(al,'zeros', [n for n in range(start,41) if small[n]==0],
                  'below dimension', [n for n in range(start,41) if small[n]<first[n]],
                  'ties', [n for n in range(start,41) if small[n]==first[n]],flush=True)
            data=list(small)
            for M in (80,160,320,640,1280,2047):
                bd=envelope(al,M)
                if M==80:assert all(bd[x]<=small[x] for x in range(41))
                low=min(bd[len(data):])
                assert low>0,(al,M,low)
                data.extend(bd[len(data):])
            ncases+=len(data)-start
    print('nonnegative layers',ncases)
