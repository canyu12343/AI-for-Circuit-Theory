"""Symbolic proof checks and three normal forms in catalogue.md."""
from ast import literal_eval
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd
from pathlib import Path
from cubic_check import decode,verdict,univariate

root=Path(__file__).resolve().parent


def add(*terms):
    z=defaultdict(int)
    for P in terms:
        for i,v in P:
            z[i]+=v
    return tuple((i,v) for i,v in sorted(z.items()) if v)


def shift(P,i,c):
    return tuple((j+i,c*v) for j,v in P)



def valuation(c):
    n=abs(c.numerator)
    assert n and c.denominator&(c.denominator-1)==0
    return (n&-n).bit_length()-c.denominator.bit_length()


def unp(v):
    return (-1)**(v%2)*Q(2)**(v//2)


def canonical(W):
    T=W[-1]
    span=T[-1][0]-T[0][0]
    assert span>0
    def one(direction):
        slope=direction*((direction*(valuation(T[0][1])-valuation(T[-1][1])))//span)
        vals=[]
        for P in W:
            L=sorted((direction*i,c*Q(2)**(i*slope)) for i,c in P)
            h=-min(valuation(z) for i,z in L)
            e=-L[0][0]
            m=Q(2)**h * (-1 if L[0][1]<0 else 1)
            assert all((z*m).denominator==1 for _,z in L)
            vals.append(tuple((i+e,int(z*m)) for i,z in L))
        key=(vals[0],*sorted(vals[1:-1]),vals[-1])
        return key
    return min(map(one,(-1,1)))

def verify(W,cert):
    A=()
    cost=-1
    for mul,L in cert:
        B=()
        for j,i,h in L:
            assert 0<=j<4 and type(i)==type(h)==int
            B=add(B,shift(W[j],i,unp(h)))
            cost+=1
        if mul is not None:
            i,h=mul
            assert type(i)==type(h)==int
            B=add(B,shift(B,i,unp(h)))
            cost+=1
        A=add(A,B)
    return A==W[-1] and cost<=5

ONE=((0,1),)


def examples():
    H=((0,1),(1,-2))
    K=((0,11),(1,2))
    T=tuple(enumerate([363,-122,-20,-88,32]))
    for j in (15,7):
        J=((0,j),(1,2))
        assert add(((0,j+1),),shift(H,0,-1))==J
        assert add(J,((0,11-j),))==K
        yield (ONE,H,J,K,T)
    H=((0,1),(1,4))
    J=((0,4),(1,15))
    K=((0,4),(1,11))
    T=tuple(enumerate([1,-11,-48,95,363]))
    assert add(shift(H,0,4),((1,-1),))==J
    assert add(J,((1,-4),))==K
    yield (ONE,H,J,K,T)


def verify_examples():
    M=(2**61+1)//3
    G={pow(2,j,M) for j in range(122)}
    assert len(G)==122 and M-1 in G
    for number,W in enumerate(examples(),1):
        one,h,j,c,t=W
        assert all(gcd(*(v for i,v in P))==1 for P in W)
        weights=[sum(abs(v) for i,v in P) for P in W]
        assert max(weights[:-1])*32+weights[-1]<2**11
        for k in ((11,12) if number<3 else (11,12,17)):
            raw=[sum(v*2**(k*i) for i,v in P)%M for P in W]
            L={0}|{x*r%M for x in G for r in raw[:-1]}
            P={(x+y)%M for x in L for y in L}
            assert all(gcd(x,M)==1 for x in P if x)
            print('example',number,'k',k,'inputs and target',raw,'singles',len(L),'pairs',len(P))
        H,J,K,T=[tuple((2*i,v) for i,v in P) for P in W[1:]]
        if number<3:
            F=add(K,shift(H,1,-2))
            G0=add(shift(F,3,1),shift(F,0,-2))
            L=add(shift(G0,1,4),shift(F,0,-1))
            Z=add(shift(L,1,2),shift(L,0,-1))
            assert add(Z,shift(G0,0,-16))==T
            U=add(K,shift(H,2,4))
            V=add(U,shift(U,2,-2))
            W0=add(shift(K,0,8),shift(K,0,4))
            Q0=add(W0,shift(V,0,-1))
            D=add(shift(Q0,0,2),Q0)
            assert add(D,shift(Q0,2,-2))==T
        else:
            F=add(H,shift(K,1,1))
            G0=add(F,shift(F,3,1))
            L=add(G0,shift(F,4,-8))
            Z=add(L,shift(L,1,-4))
            assert add(Z,shift(G0,2,1))==T
            U=add(H,shift(K,2,-4))
            V=add(U,shift(U,2,4))
            W0=add(K,shift(K,0,4))
            Q0=add(V,shift(W0,4,1))
            D=add(Q0,shift(Q0,2,-4))
            assert add(D,shift(Q0,2,1))==T
    return {canonical(W):i for i,W in enumerate(examples(),1)}


def check_families():
    special=verify_examples()
    assert len(special)==3
    path=root/'catalogue_templates.txt'
    certificates=[literal_eval(s) for s in path.read_text(encoding='utf-8-sig').splitlines()]
    assert len(certificates)==36

    @lru_cache(None)
    def test(W):
        key=canonical(W)
        for cert in certificates:
            if verify(key,cert):
                assert key not in special
                return 'identity'
        return 'exception '+str(special[key])

    all_results=Counter()
    for t,tag in enumerate(('catalogue_grid','catalogue_triple')):
        cnt=Counter()
        with (root/(tag+'.txt')).open(encoding='utf-8-sig') as src:
            for i,line in enumerate(src,1):
                try:
                    (typ,f,k),C=decode(line)
                    assert typ==t
                    result=verdict(t,k,*C)
                    if result=='unresolved':
                        assert k==1
                        A,B,E,O,T,older=C
                        W=tuple(univariate(P) for P in (*older,T))
                        result=test(W)
                        if result.startswith('exception'):
                            assert W[-1][-1][0]==4
                            print(result,tag,'record',i,'diagram',f)
                    cnt[result]+=1
                except Exception:
                    print('ERROR',tag,i,line)
                    raise
        print(tag,sum(cnt.values()),sorted(cnt.items()))
        all_results.update(cnt)
    for i in (1,2,3):
        assert all_results['exception '+str(i)]==1
    print('All other families have been discharged.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    check_families()
