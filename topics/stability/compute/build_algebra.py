"""Optional independent reconstruction by a branching search and sparse integer row reduction."""
import json
from pathlib import Path
from itertools import combinations,product
from math import gcd
from collections import defaultdict,Counter
def rows():
 T=[[],[],[]]
 for i,j,u in product(range(2),range(2),range(3)):
    T[(i+j+u)%3].append((i,j,int(u==1),int(u==2)))
 d=Counter()
 for a,b,s in [(1,1,1),(0,2,-1)]:
    for x,y in product(T[a],T[b]):d[tuple(i+j for i,j in zip(x,y))]+=s
 return T,{x:t for x,t in d.items()if t}
def norm(r):
 g=gcd(*r)
 if not g:return r
 if next(i for i in r if i)<0:g=-g
 return tuple(i//g for i in r)
def reduce_(x,U):
 for u in U:
    j=next(i for i in range(4)if u[i])
    v=x[j]
    if v:x=tuple(m*u[j]-b*v for m,b in zip(x,u))
 return norm(x)
def diff(x,y):return tuple(i-j for i,j in zip(x,y))
def add(U,x):
 j=next(i for i in range(4)if x[i])
 R=[x]+[norm(tuple(m*x[j]-b*u[j] for m,b in zip(u,x)))for u in U]
 return tuple(sorted(R,reverse=True))
def eqClass(U,terms):
 G=[]
 for x in terms:
    for vs in G:
        if not any(reduce_(diff(x,vs[0]),U)):
            vs.append(x);break
    else:G.append([x])
 return G
def admissible(r):return (r[0]+r[1]+r[2]-r[3])%3==0
def find():
 T,rows_=rows();seen=set()
 def go(U):
    if U in seen:return
    seen.add(U)
    if len(U)==4 or not all(map(admissible,U)):return
    G=eqClass(U,rows_)
    if all(len(vs)>=2 for vs in G):
        yield U,G
    else:
        x=next(vs[0]for vs in G if len(vs)==1)
        for vs in G:
            y=vs[0]
            if y==x:continue
            z=reduce_(diff(x,y),U)
            if admissible(z):yield from go(add(U,z))
 yield from go(())
import math
G=list(find());T,Y=rows()
from fractions import Fraction
def slope(U):
 d=[Fraction(-u[-1],u[k]) for k,u in enumerate(U)]+[Fraction(1)]
 L=math.lcm(*(z.denominator for z in d))
 return tuple(int(t*L)for t in d)
def dot(a,b):return sum(u*v for u,v in zip(a,b))

import math
def weight(v,x):return sum(a*b for a,b in zip(v,x))
def plus(u,v):return tuple(a+b for a,b in zip(u,v))
def obligation(v):
 a,b,c,d=v
 if c+d==0:return {(0,0,i-2,i-2):z for i,z in enumerate((1,-8,22,-24,9))}
 if a==b:return {(0,0,0,0):1,(-1,1,0,0):1}
 return {(0,0,0,0):1}
def normalize(row):
 g=math.gcd(*row.values())
 if g>1:return {i:c//g for i,c in row.items()}
 return row
def axpy(r,s,t):
 d=math.gcd(r[t],s[t]);a,b=s[t]//d,r[t]//d
 u={x:y*a for x,y in r.items()}
 for x,y in s.items():
    z=u.get(x,0)-b*y
    if z:u[x]=z
    elif x in u:del u[x]
 return normalize(u)
def certify(v,D):
 T,Y=rows()
 L=defaultdict(dict)
 for x,t in Y.items():L[weight(v,x)][x]=t
 cols=[r for r in product(range(-D,D+1),repeat=4)if weight(v,r)==0]
 cols.sort(key=lambda r:(max(map(abs,r)),sum(map(abs,r)),r))
 pos={c:i+1 for i,c in enumerate(cols)}
 gens=[]
 for b,f in sorted(L.items()):
    ref=min(f)
    for y in cols:
        m=diff(y,ref)
        if all(plus(m,a)in pos for a in f):
            u={pos[plus(m,a)]:z for a,z in f.items()}
            gens.append((b,m,u))
 gens.sort(key=lambda k:(max(k[2]),len(k[2])))
 H={}
 def reduceQ(q):
    while q:
        x=max(q)
        if x not in H:return q
        q=axpy(q,H[x],x)
    return q
 o=obligation(v)
 if any(a not in pos for a in o):return
 target={pos[a]:b for a,b in o.items()};target[0]=1
 for j,(_,m,u)in enumerate(gens,1):
    g=reduceQ({**u,-j:1})
    if not g:continue
    i=max(g)
    if i<=0:continue
    H[i]=g
    if i==max(target):
        target=reduceQ(target)
        if max(target)==0:
            return (target[0],[(t,*gens[-e-1][:2])for e,t in sorted(target.items())if e<0])

def go():
 out=[]
 for U,B in G:
    assert len(U)==3
    v=slope(U)
    for D in range(1,5):
        m=certify(v,D)
        if m:
            out.append([v,*m]);break
    else:raise AssertionError(v)
 out.sort()
 assert len(out)==30
 p=Path(__file__).with_name('algebra.json')
 raw=(json.dumps(out,separators=(',',':'))+'\n').encode()
 if not p.exists():p.write_bytes(raw)
 assert p.read_bytes()==raw
if __name__=='__main__':go()
