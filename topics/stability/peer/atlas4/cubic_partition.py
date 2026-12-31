"""Independent degree and mod-9 coverage check for cubic.md.

Enumerate by support subsets and direct interval sums. Compare individual
degree tuples and sign partitions to a temporary instrumented build stopped
immediately before the coefficient search. Requires Python 3.10+ and g++.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os


def get_cpp(root,work):
    prog=(root/'cubic_families.cpp').read_text(encoding='utf-8-sig')
    early='++total.states;'
    branch='local.clear();explore(Rows{},tri);'
    assert prog.count(early)==prog.count(branch)==1
    prog=prog.replace(early,early+r"""
    std::printf("D %d",F.id);
    for(int d:z)std::printf(" %d",d);
    std::printf(" /");
    for(int m:F.t)std::printf(" %d",m);
    std::puts("");
    """).replace(branch,r"""
       std::printf("S %d %d",F.id,tau);
       for(int d:z)std::printf(" %d",d);
       std::puts("");
    """)
    env=os.environ.copy()
    env.update(TMPDIR=str(work),TEMP=str(work),TMP=str(work))
    src=work/'degree_dump.cpp'
    src.write_text(prog,encoding='utf-8')
    exe=work/('degree_dump.exe' if os.name=='nt' else 'degree_dump')
    run(['g++','-std=c++17','-O2',str(src),'-o',str(exe)],
        env=env,cwd=work,check=True)
    for typ in (0,1):
        rec=run([str(exe),str(typ)],cwd=work,env=env,check=True,
                capture_output=True,text=True)
        emitted=defaultdict(set)
        signs=defaultdict(lambda:defaultdict(int))
        raw={}
        for row in rec.stdout.splitlines():
            if row.startswith('D '):
                a,b=row[2:].split('/')
                index,*d=map(int,a.split())
                m=tuple(sorted(map(int,b.split())))
                assert m==raw.setdefault(index,m)
                assert tuple(d) not in emitted[index]
                emitted[index].add(tuple(d))
            else:
                assert row.startswith('S ')
                index,tau,*d=map(int,row[2:].split())
                signs[index][tuple(d)] |= 1<<tau
        yield typ, emitted, signs, raw


def diagrams():
    for f in range(3):
        for i,j in combinations_with_replacement(range(3),2):
            for other in range(3):
                if 2 not in (i,j,other) or i==j==other:
                    continue
                if f==2 and min(i,j,other)>0:
                    continue
                if f==0:
                    if 1 not in (i,j,other):
                        continue
                    transpose=(0,2,1)
                    alt=tuple(sorted((transpose[i],transpose[j])))+(transpose[other],)
                    if alt < (i,j,other):
                        continue
                for swap in (0,1):
                    yield f,i,j,other,swap


def left_patterns(f,i,j,other,swap):
    unit=(0,)
    H=(0,16)
    J=((0,32),(0,16,32),(0,16,32,48))[f]
    V=unit,H,J
    K=V[i]+tuple(x+64 for x in V[j])
    D=V[other]
    A,B=(D,K) if swap else (K,D)
    return A,tuple(x+128 for x in B)


def right_patterns(t):
    if t==0:
        full=[u+v for u,v in product((0,1,2),(0,4,8)) if (u,v)!=(1,4)]
        odd=10
    else:
        full=list(range(8))+[8]
        odd=7
    return tuple(tuple(m for m in full if (m&odd).bit_count()%2==p) for p in (0,1))


@lru_cache(maxsize=None)
def surviving_intervals(support,loss):
    # An arbitrary subset of repeated levels can disappear, subject only
    # to a cap on the number of raw terms lost. All actual cases occur.
    n=Counter(support)
    repeated=[v for v in n if n[v]>=2]
    intervals=set()
    for bits in product((0,1),repeat=len(repeated)):
        gone={j for j,b in zip(repeated,bits) if b}
        if sum(n[u] for u in gone)>loss:
            continue
        rest=n.keys()-gone
        if rest:
            intervals.add((min(rest),max(rest)))
    return intervals


def extent(P):
    return min(P),max(P)


def span(I):
    return I[1]-I[0]


def width(A,B,dx=0):
    return max(A[1],B[1]+dx)-min(A[0],B[0]+dx)


def right_degrees(t):
    if t==0:
        even=range(-4,5,2)
        odd=range(-5,6,2)
        for a,b,c,d in product(even,odd,even,odd):
            orbit=[(a,b,c,d),(c,d,a,b)]
            orbit += [tuple(-i for i in p) for p in orbit]
            if (a,b,c,d)!=min(orbit):
                continue
            E=extent((0,a,c,b+d))
            O=extent((b,d,b+c,a+d))
            if width(E,O)<6:
                yield (a,b,c,d),E,O
    else:
        for a,b,c in combinations_with_replacement([1,3,5],3):
            for d in range(-4,5,2):
                for E in surviving_intervals((0,a+b,a+c,b+c,d),2):
                    for O in surviving_intervals((a,b,c,a+b+c),2):
                        if width(E,O)<6:
                            yield (a,b,c,d),E,O


def assignment_set(t,f,i,j,other,swap):
    output=set()
    right=list(right_degrees(t))
    for u,v in product(range(0,7,2),range(-6,7,2)):
        if f!=1 and v<0:
            continue
        H=(0,u)
        J=((0,v),(0,u,v),(0,u,v,u+v))[f]
        if span(extent(J))>6:
            continue
        V=(0,),H,J
        D=extent(V[other])
        for w in range(-12,13,2):
            if i==j and w<0:
                continue
            shifted=tuple(w+x for x in V[j])
            terms=V[i]+shifted
            if abs(min(V[i])-min(shifted))>6:
                assert set(V[i]).isdisjoint(shifted) and span(extent(terms))>6
                continue
            for KL in surviving_intervals(terms,len(terms)):
                if span(KL)>6:
                    continue
                A,B=(D,KL) if swap else (KL,D)
                for first,E,O in right:
                    x=A[0]+O[0]-B[0]-E[0]
                    if A[1]+O[1]!=x+B[1]+E[1]:
                        continue
                    if width(A,B,x)+width(E,O)==6:
                        output.add(first+(u,v,w,x))
    return output


bits=[tuple(i for i in range(8) if (m>>i)&1) for m in range(256)]


def partition(raw,d):
    g=defaultdict(list)
    for m in raw:
        g[sum(d[j] for j in bits[m])].append(m)
    return tuple(sorted(tuple(v) for v in g.values()))


sgn=[tuple(1-2*((m&t).bit_count()%2) for m in range(256)) for t in range(128)]


@lru_cache(maxsize=20000)
def mod3(group):
    return sum(1<<i for i,s in enumerate(sgn)
               if sum(s[m] for m in group)%3==0)


def in_span(columns,y):
    # Column reduction in the equation space, independent of the
    # row-reduction test of the C++ implementation.
    piv={}
    for col in columns+[y]:
        v=col
        for j,b in piv.items():
            if v[j]:
                v=tuple((x-v[j]*z)%3 for x,z in zip(v,b))
        if col is y:
            return not any(v)
        if any(v):
            j=next(i for i,x in enumerate(v) if x)
            piv[j]=tuple(x*v[j]%3 for x in v)
    raise RuntimeError()


def allowed(groups):
    candidates=(1<<128)-1
    for group in groups:
        candidates &= mod3(group)
        if not candidates:
            return 0
    good=0
    while candidates:
        c=candidates&-candidates
        candidates-=c
        s=sgn[c.bit_length()-1]
        y=tuple((sum(s[m] for m in G)//3)%3 for G in groups)
        rows=[]
        for G in groups:
            row=[0]*8
            for m in G:
                for i in bits[m]:
                    row[i]+=s[m]
            rows.append(tuple(x%3 for x in row))
        if in_span(list(zip(*rows)),y):
            good |= c
    return good


def audit(root):
    with TemporaryDirectory(dir=root) as work:
        for t,emitted,signs,raw in get_cpp(root,Path(work)):
            totals=[0]*4
            diagrams_seen=set()
            for indices in diagrams():
                code=int(''.join(map(str,indices)))
                diagrams_seen.add(code)
                A,B=left_patterns(*indices)
                E,O=right_patterns(t)
                expected=tuple(sorted([m+q for m,q in product(A,O)]+
                                      [m+q for m,q in product(B,E)]))
                words=assignment_set(t,*indices)
                assert words==emitted[code],(t,code,len(words),len(emitted[code]))
                assert not words or raw[code]==expected
                partitions={partition(expected,d) for d in words}
                partitions={p for p in partitions if all(len(g)>=2 for g in p)}
                have={partition(expected,d):m for d,m in signs[code].items()}
                good=0
                for p in partitions:
                    s=allowed(p)
                    assert have.get(p,0)==s
                    good+=s.bit_count()
                assert have.keys()<=partitions
                for j,n in enumerate([len(words),len(partitions),len(have),good]):
                    totals[j]+=n
            assert len(diagrams_seen)==44 and set(emitted)==diagrams_seen
            print('type',t,'degrees, partitions, mod9, sign choices',totals)
            required=([24217,21656,9522,107373],[5935,5627,875,12409])[t]
            assert totals==required
    print('All degree tuples, masks, partitions and mod-9 sign sets matched.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    audit(Path(__file__).resolve().parent)
