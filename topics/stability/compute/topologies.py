"""Bidirectional enumeration of live acyclic programs up to five gates."""
from itertools import combinations,combinations_with_replacement,product

def collect(l,n,p):
 if not n:
    yield tuple(sorted(l)),p
    return
 for i in range(1,len(l)+1):
    for v in sorted(set(combinations(l,i))):
        L=list(l)
        for x in v:L.remove(x)
        if i==1:k=v[0];q=p
        else:k=len(p)+1;q=p+(v,)
        yield from collect(sorted(L+[k,k]),n-1,q)


def graphs(n):
 adj=[tuple(combinations_with_replacement(range(i),2))for i in range(1,n+1)]
 out={}
 for G in product(*adj):
    if any(not any(i in g for g in G[i:])for i in range(1,n)):continue
    W=[[]for _ in range(n+1)];W[n].append(0)
    blocks=[]
    for i in range(n,0,-1):
        t=W[i][0]
        if len(W[i])>1:
            blocks.append(tuple(sorted(W[i])));t=len(blocks)
        for j in G[i-1]:W[j].append(t)
    z=tuple(sorted(W[0])),tuple(blocks)
    out.setdefault(z,[]).append(G)
 return out