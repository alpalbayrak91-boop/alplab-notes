"""Finite adversarial audit of JM collision bounds over equality patterns.

For every cycle type of support 2..9 we enumerate restricted growth strings.
A DAG on labels represents all constraints center > endpoint. Dynamic
programming counts all linear extensions, independent of the point count n.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, prod

def types(n,k=2):
    if n==0: yield ()
    for j in range(k,n+1):
        for t in types(n-j,j):
            yield (j,)+t

def patterns(s,w=(0,),high=0):
    if len(w)==s:
        yield w
        return
    for j in range(high+2):
        yield from patterns(s,w+(j,),max(j,high))

def test(tau,all_pat):
    s=sum(tau)
    first=0
    groups=[]
    for length in tau:
        groups.append(tuple(range(first,first+length)))
        first+=length
    centers={g[0]:len(g) for g in groups}
    cnt=Counter()
    for pat in all_pat:
        b=max(pat)+1
        e=s-b
        before=[0]*b
        sig=list(range(b))
        for g in groups:
            i=pat[g[0]]
            for pos in g[1:]:
                j=pat[pos]
                before[i] |= 1<<j
                sig[i],sig[j]=sig[j],sig[i]
        if any(mask>>u&1 for u,mask in enumerate(before)):continue
        @lru_cache(None)
        def orders(remaining):
            if not remaining:return 1
            return sum(orders(remaining^(1<<u)) for u,mask in enumerate(before)
                       if (remaining>>u)&1 and not mask&remaining)
        count=orders((1<<b)-1)
        if not count:continue
        cnt[e]+=count
        moved=sum(i!=v for i,v in enumerate(sig))
        assert s-4*e<=moved<=s-e,(tau,pat,moved)
        weight=1
        for u in range(b):
            slots=[i for i,v in enumerate(pat) if v==u]
            root=max(slots,key=lambda i:centers.get(i,0))
            for i in slots:
                if i!=root:
                    weight*=min(centers[i],centers[root]) if i in centers and root in centers else 2
        assert count*prod(tau)<=weight*factorial(b),(tau,pat,count,weight)
    assert cnt[0]*prod(tau)==factorial(s)
    for e,c in cnt.items():
        assert F(c*prod(tau),factorial(s-e))<=F(5*s*s,4)**e/factorial(e)
    return sum(cnt.values())

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    total=0
    for s in range(2,10):
        pats=list(patterns(s)); cycs=list(types(s))
        tot=sum(test(t,pats) for t in cycs)
        total+=len(cycs)*len(pats)
        print('s',s,'types',len(cycs),'patterns',len(pats),'feasible labeled orders',tot,flush=True)
    print('PASS type/pattern pairs checked',total)
