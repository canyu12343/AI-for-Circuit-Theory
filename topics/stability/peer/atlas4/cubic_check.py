"""Positive symbolic certificates for cubic.md. Standard library, Python 3.9+."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
from three_verify import (plus,times,weight,quotient,two_gates,expansions,
                          vec_sub,binary_unit,scale,univariate,add_univariate)

def repeated(E, O):
    """Sufficient tests by actually contracting disjoint pairs.

    Each step represents one common binary gate.  All multipliers on a
    given input have first been translated by the same amount to make
    every exponent difference used here even.
    """
    def solve(H, left):
        if len(H) <= left+1:
            return True
        if len(H) > 2**left:
            return False
        by = defaultdict(list)
        for i,j in combinations(range(len(H)),2):
            x,d,s = H[i]
            y,e,t = H[j]
            by[(x,y,vec_sub(e,d),t/s)].append((i,j))
        for pairs in by.values():
            top = min(len(pairs), len(H)//2)
            for count in range(top,1,-1):
                for L in combinations(pairs,count):
                    used = {v for edge in L for v in edge}
                    if len(used) != 2*count:
                        continue
                    before = tuple(v for i,v in enumerate(H) if i not in used)
                    added = tuple((10-left, H[i][1], H[i][2]) for i,j in L)
                    if solve(before+added, left-1):
                        return True
        return False

    def label(j, X):
        return tuple((j,vec_sub(e, X[0][0]),c) for e,c in X)

    return any(solve(label(0,U)+label(1,V), 5)
               for U in expansions(E) for V in expansions(O))


def decode(line):
    meta = list(map(int,line.split()))
    t,f,k,tau = meta[:4]
    deg = meta[4:12]
    assert 0<=tau<128 and t in (0,1)
    assert sum((j%2)<<i for i,j in enumerate(deg))==(138,135)[t]
    assert 1 <= k <= 7 and len(meta) == 12+8*(k+1)
    variables = [meta[12+i*(k+1):12+(i+1)*(k+1)] for i in range(8)]
    if k==1:
        assert gcd(*(v[1] for v in variables)) == 1
        assert sum((v[1]%2)<<i for i,v in enumerate(variables))==(138,135)[t]
    X = [((tuple(v[1:]), Q(-2)**v[0]*(-1)**((tau>>i)&1)),)
         for i,v in enumerate(variables)]
    a,b,c,d,u,v,w,x = X
    one = (((0,)*k,Q(1)),)
    H = plus(one,u)
    J = plus(one,v)
    S = plus(H,v)
    M = times(H,J)
    if t==0:
        E = plus(one,a,c,times(b,d))
        O = plus(b,d,times(b,c),times(a,d))
    elif t==1:
        E = plus(one,times(a,b),times(a,c),times(b,c),d)
        O = plus(a,b,c,times(times(a,b),c))
    second,l,r,p,sw=map(int,str(f).zfill(5))
    L=(one,H,(J,S,M)[second])
    K=plus(L[l],times(w,L[r]))
    A,B0=(L[p],K) if sw else (K,L[p])
    B = times(x,B0)
    assert A and B and E and O
    assert not plus(times(A,O),times(B,E))
    T = plus(times(A,E),times(B,O))
    assert T
    if k==1:
        assert all(e[0]%2==0 for P in (A,B0,E,T) for e,_ in P)
        assert all(e[0]%2==1 for P in (B,O) for e,_ in P)
    older = (*L,K)
    return (t,f,k), (A,B,E,O,T,older)


def alias(P,Q_):
    if len(P)!=len(Q_):
        return False
    (e,z),(d,w)=P[0],Q_[0]
    return binary_unit(z/w) and scale(Q_,vec_sub(e,d),z/w)==P

@lru_cache(maxsize=4096)
def verdict(t,k,A,B,E,O,T,older):
    if any(alias(U,V) for U,V in combinations(older,2)):
        return 'alias'
    if weight(T)<=6:
        return 'root'
    for U,V in ((A,B),(B,A)):
        W = quotient(U,V)
        if W and weight(W)<=2:
            assert times(V,W) == U
            return 'ratio'
    for U,V in ((E,A),(O,B)):
        W = quotient(U,V)
        if W:
            assert times(V,W)==U
            if weight(W)<=2:
                return 'transpose'
            if two_gates(W) and weight(A)+weight(B)<=4:
                return 'norm'
    if two_gates(E) and two_gates(O):
        return 'project'
    if repeated(E,O):
        return 'pairs'
    if k==1 and last_cases(T,older):
        return 'table'
    return 'unresolved'



# For each of two distinct earlier labels, list the degree and coefficient
# of every signed binary monomial to apply to it.
table = [
 (((0,1),(1,8)), ((1,1),(2,2),(2,8),(3,1))),
 (((0,1),(1,4),(1,1)), ((2,-4),(2,-1),(3,-1))),
 (((1,-4),(2,-8)), ((0,8),(1,1),(1,4),(3,8))),
 (((0,16),(1,2)), ((1,8),(2,-1),(3,8))),
 (((0,8),(1,8)), ((1,2),(2,1),(2,8),(3,16)))
]


def last_cases(T,older):
    def score(h):
        return (max(abs(c).bit_length() for P in (T,)+older
                    for i,c in univariate(P,h)),abs(h))
    h=min(range(-8,9),key=score)
    versions=[]
    for direction in (1,-1):
        V=tuple(univariate(P,h,direction) for P in (*older,T))
        versions.append(V)
        versions.append(tuple(tuple((i,c*(-1)**i) for i,c in P) for P in V))
    *S,W=min(versions)
    for D,A in permutations(S,2):
        for R,L in table:
            assert len(R)+len(L)<=6
            V=()
            for P,terms in ((D,R),(A,L)):
                for j,z in terms:
                    assert binary_unit(Q(z))
                    V=add_univariate(V,P,j,z)
            if V==W:
                return True
    return False


def verify(name,t):
    cnt=Counter()
    with Path(__file__).with_name(name+'.txt').open(encoding='utf-8-sig') as source:
        for i,line in enumerate(source,1):
            try:
                (typ,f,k),C=decode(line)
                assert typ==t
                result=verdict(t,k,*C)
                if result=='unresolved':
                    raise ValueError((line,C))
                cnt[result]+=1
            except Exception:
                print('ERROR',name,i)
                raise
    print(name,'checked',sum(cnt.values()),'families',sorted(cnt.items()))
    return cnt


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    total=verify('cubic_grid',0)+verify('cubic_triple',1)
    assert sum(total.values())==15334
    print('verified',sum(total.values()),'records',sorted(total.items()))
