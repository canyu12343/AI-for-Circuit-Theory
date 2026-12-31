"""Verify the remaining homogeneous polynomial cases in three.md.

The C++ program enumerates degree and coefficient relations.  Each line of
its standard output specifies one family of assignments.  This checker
constructs Laurent polynomials over the free coordinates with exact
rational coefficients.  Every family must pass an upper-bound test.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path


def vec_add(a, b):
    return tuple(i+j for i,j in zip(a,b))


def vec_sub(a, b):
    return tuple(i-j for i,j in zip(a,b))


def combine(terms):
    z = defaultdict(Q)
    for degree, c in terms:
        z[degree] += c
    return tuple((e,v) for e,v in sorted(z.items()) if v)


def plus(*A):
    return combine(t for P in A for t in P)


def scale(A, shift, unit):
    return tuple((vec_add(e, shift), c*unit) for e,c in A)


def times(A,B):
    return combine((vec_add(i,j), c*d) for i,c in A for j,d in B)


def dyadic(c):
    d = c.denominator
    return d > 0 and (d & (d-1)) == 0


def binary_unit(c):
    n = abs(c.numerator)
    return n > 0 and (n & (n-1)) == 0 and dyadic(c)


def valuation(c):
    n = abs(c.numerator)
    assert n and dyadic(c)
    return (n & -n).bit_length() - c.denominator.bit_length()


def quotient(A, B):
    """Only a quotient with at most four terms is sought."""
    H = []
    for _ in range(4):
        if not A:
            break
        e = vec_sub(A[0][0], B[0][0])
        c = A[0][1] / B[0][1]
        if not dyadic(c):
            return ()
        H.append((e,c))
        A = plus(A, scale(B,e,-c))
    return () if A else tuple(H)


@lru_cache(None)
def signed(n):
    """Shortest signed binary expansions, as a finite source of identities."""
    if n < 0:
        return tuple(tuple(-c for c in L) for L in signed(-n))
    if n < 2:
        return ((1,),) if n else ((),)
    if n % 2 == 0:
        return tuple(tuple(2*c for c in L) for L in signed(n//2))
    opts = [(u,) + tuple(2*c for c in L)
            for u in (1,-1) for L in signed((n-u)//2)]
    k = min(map(len,opts))
    return tuple(L for L in opts if len(L)==k)


def choices(coeff):
    assert dyadic(coeff)
    return [tuple(Q(c,coeff.denominator) for c in L)
            for L in signed(coeff.numerator)]


def weight(P):
    total = 0
    for e,c in P:
        V = choices(c)[0]
        assert sum(V)==c and all(binary_unit(d) for d in V)
        total += len(V)
    return total


def expansions(P):
    for C in product(*(choices(c) for _,c in P)):
        terms = tuple((e,d) for (e,_),Z in zip(P,C) for d in Z)
        assert combine(terms)==P and all(binary_unit(c) for _,c in terms)
        yield terms


def two_gates(P):
    if not P:
        return False
    w = weight(P)
    if w <= 3:
        return True
    if w != 4:
        return False
    for H in expansions(P):
        for a,b,c,d in permutations(H):
            if times((a,),(d,)) == times((b,),(c,)):
                return True
    return False


def repeated(E,O):
    """Two disjoint translated copies of one pair in a seven-term sum."""
    if weight(E)+weight(O) != 7:
        return False
    for U in expansions(E):
        for V in expansions(O):
            H = [(0,e,c) for e,c in U] + [(1,e,c) for e,c in V]
            by = defaultdict(list)
            for i,j in combinations(range(len(H)),2):
                x,d,s = H[i]
                y,e,t = H[j]
                key = x,y,vec_sub(e,d),t/s
                if any(i!=a and j!=a and i!=b and j!=b for a,b in by[key]):
                    return True
                by[key].append((i,j))
    return False


def decode(line):
    meta = list(map(int,line.split()))
    t,f,k,tau = meta[:4]
    assert 0 <= tau < 128
    assert 1 <= k <= 6 and len(meta) == 4+7*(k+1)
    variables = [meta[4+i*(k+1):4+(i+1)*(k+1)] for i in range(7)]
    if k==1:
        assert gcd(*(v[1] for v in variables)) == 1
        assert sum((v[1]%2)<<i for i,v in enumerate(variables))==(74,71,79)[t]
    X = [((tuple(v[1:]), Q(-2)**v[0]*(-1)**((tau>>i)&1)),)
         for i,v in enumerate(variables)]
    a,b,c,d,u,v,x = X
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
    else:
        assert t==2 and f in (1,3,4,6)
        E,O = one,()
        for z in (a,b,c,d):
            E,O = plus(E,times(z,O)), plus(O,times(z,E))
    A,B0 = ((one,S), (S,one), (one,M), (M,one),
            (H,J), (H,S), (S,H))[f]
    B = times(x,B0)
    assert A and B and E and O
    assert not plus(times(A,O),times(B,E))
    T = plus(times(A,E),times(B,O))
    assert T
    if k==1:
        assert all(e[0]%2==0 for P in (A,B0,E,T) for e,_ in P)
        assert all(e[0]%2==1 for P in (B,O) for e,_ in P)
    older = (one,H,(S,S,M,M,J,S,S)[f])
    return (t,f,k), X, (A,B,E,O,T,older)


def univariate(P, h=0, direction=1):
    """Change coordinate Z^2 to +/- degree and rescale by a binary power.
    Independently normalize the inputs by units. All their degrees are even.
    """
    assert all(i[0]%2 == 0 for i,_ in P)
    if not P:
        return ()
    V = sorted((direction*(i[0]//2),v * Q(2)**(h*(i[0]//2))) for i,v in P)
    base = V[0][0]
    unit = Q(2)**min(valuation(v) for i,v in V)
    if V[0][1]<0:
        unit = -unit
    assert all((v/unit).denominator==1 for _,v in V)
    return tuple((i-base, int(v/unit)) for i,v in V)


def add_univariate(P, Q_, h=0, m=1):
    c = defaultdict(int,dict(P))
    for j,z in Q_:
        c[j+h] += m*z
    return tuple((i,v) for i,v in sorted(c.items()) if v)


# Every triple (j,i,c) denotes c Y^i times the j-th normalized input.
six_certificates = (
    ((2,0,2),(2,1,-1),(0,1,-2),(0,2,-4),(0,2,1),(1,5,-4)),
    ((1,0,1),(2,1,1),(1,2,-2),(2,6,4),(0,8,8)),
    ((2,0,2),(0,1,-4),(1,1,1),(0,3,-2),(0,5,-4),(0,6,8)),
    ((0,0,1),(1,1,-2),(2,4,-1),(0,4,-2),(0,7,1),(0,9,-1)),
    ((1,0,1),(1,4,1),(2,6,2),(0,7,-4),(0,7,1)),
    ((1,0,1),(0,2,1),(1,5,2),(1,7,-1),(0,7,-2),(0,9,1)),
    ((2,0,1),(2,4,2),(2,5,-1),(0,6,-2),(1,9,-1)),
    ((1,0,1),(0,4,1),(0,5,2),(0,6,-1),(2,7,-1),(0,9,1)),
    ((1,0,1),(0,4,2),(0,5,-1),(0,6,2),(0,7,-1),(1,10,1)),
    ((2,0,1),(0,1,1),(0,3,2),(1,5,-2),(2,7,4),(1,8,-4)),
    ((1,0,1),(0,3,-2),(1,4,-2),(0,7,1),(0,8,1)),
    ((0,0,1),(2,1,-1),(1,4,1),(1,5,2),(1,6,-1),(1,7,-1)),
    ((2,0,1),(2,4,2),(2,5,-1),(0,6,-2),(0,9,-1),(0,10,1)),
    ((1,0,1),(2,4,1),(1,6,1),(0,7,4),(0,8,-2),(0,9,-2)),
    ((1,0,2),(0,1,-8),(0,1,1),(0,2,-1),(1,3,-2),(0,6,8)),
    ((2,0,1),(1,2,2),(0,3,-4),(0,6,2),(0,7,1),(0,8,1)),
    ((2,0,1),(2,2,1),(2,5,-1),(2,6,-1),(0,7,4),(0,9,-2)),
    ((2,0,1),(2,4,2),(1,5,1),(1,6,-1),(0,10,1)),
    ((0,0,1),(0,1,-2),(2,3,1),(1,4,1),(0,8,1)),
    ((2,0,1),(0,1,1),(0,6,-1),(0,7,4),(0,8,-2),(0,9,-2)),
)


def shifted_sum(S,T):
    for V in six_certificates:
        W = ()
        assert 1 <= len(V) <= 6
        for k,h,m in V:
            assert binary_unit(Q(m))
            W = add_univariate(W,S[k],h,m)
        if W==T:
            return True
    return False


def extra(S,T):
    # (1+Y)[(2Y^4-1)B+Y^3 A] + (2-8Y^7)A
    for A,B in permutations(S,2):
        G = add_univariate(tuple((i,-c) for i,c in B), B, 4, 2)
        D = add_univariate(G,A,3)
        C = add_univariate(D,D,1)
        R = add_univariate(tuple((i,2*c) for i,c in A), A, 7,-8)
        if add_univariate(C,R) == T:
            assert A==((0,1),(1,-1))
            assert B==((0,1),(1,-1),(2,2))
            assert T==tuple(enumerate([1,-2,-1,-1,2,-1,2,-4,8]))
            return True
    return False


@lru_cache(maxsize=1024)
def direct(T,older):
    def score(h):
        return (max(abs(c).bit_length() for P in (T,)+older
                    for i,c in univariate(P,h)),abs(h))
    h = min(range(-6,7),key=score)
    versions = []
    for direction in (1,-1):
        V = tuple(univariate(P,h,direction) for P in (*older,T))
        versions.append(V)
        versions.append(tuple(tuple((i,c*(-1)**i) for i,c in P) for P in V))
    *S,W = min(versions)
    if extra(S,W):
        return 'explicit'
    if shifted_sum(S,W):
        return 'six'
    return None


@lru_cache(maxsize=1024)
def verdict(k, A,B,E,O,T,older):
    for U,V,R in ((A,B,O),(B,A,E)):
        W = quotient(U,V)
        if W and weight(W)<=2 and weight(R)<=4:
            assert times(V,W) == U
            return 'ratio'
    for U,V in ((E,A),(O,B)):
        W = quotient(U,V)
        if two_gates(W):
            assert times(V,W) == U
            return 'transpose'
    if repeated(E,O):
        return 'pairs'
    if weight(T)<=6:
        return 'root'
    if k==1:
        return direct(T,older)
    return None


def certify(line):
    (t,f,k),X,C = decode(line)
    if t==2:
        assert any(not plus(i,j) for i,j in combinations(X[:4],2))
        return (t,f,k),'opposite'
    r = verdict(k,*C)
    if r is None:
        raise ValueError(f"No certificate for {line} giving {C}")
    return (t,f,k),r


files = {
    'grid_all':(0,{0:552,1:600,2:224,3:112,4:2288,5:720,6:544}),
    'triple_all':(1,{0:0,1:0,2:0,3:0,4:960,5:192,6:288}),
    'odd1':(2,{1:0}),
    'odd34':(2,{3:32,4:816}),
    'odd6':(2,{6:32})
}


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    total = Counter()
    header = ('ratio','transpose','pairs','root','six','explicit','opposite')
    print('type.diagram   total     k1     k2     k3   '+' '.join(f'{h:>9}' for h in header))
    for name,(t,wanted) in files.items():
        observed = Counter()
        with Path(__file__).with_name(name+'.txt').open(encoding='utf-8-sig') as source:
            for i,line in enumerate(source,1):
                try:
                    (typ,f,k),v = certify(line)
                    assert typ == t and f in wanted and k in range(1,4)
                    observed[f] += 1
                    total[t,f,'total'] += 1
                    total[t,f,k] += 1
                    total[t,f,v] += 1
                except Exception:
                    print(name,'line',i)
                    raise
        assert all(observed[f] == v for f,v in wanted.items())
        for f in wanted:
            row = [total[t,f,z] for z in ('total',1,2,3)+header]
            print(f'{t}.{f:<9} '+ ' '.join(f'{i:6}' for i in row[:4])+
                  '   '+' '.join(f'{i:9}' for i in row[4:]))
    out = [sum(v for (_,_,j),v in total.items() if j==z)
           for z in ('total',1,2,3)+header]
    print('all         '+ ' '.join(f'{i:6}' for i in out[:4])+
          '   '+' '.join(f'{i:9}' for i in out[4:]))
    assert sum(out[1:4]) == out[0] == sum(out[4:]) == 7360
    print('All listed families have a five-gate construction.')


if __name__ == '__main__':
    main()
