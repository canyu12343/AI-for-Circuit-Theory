"""Integer certificate checker for the order-three obstruction, standard library only."""
from pathlib import Path
import json,hashlib
if not __debug__:raise RuntimeError("enable assertions")
from itertools import combinations,product
from math import gcd
from collections import Counter
def norm(r):
 g=gcd(*r)
 if not g:return tuple(r)
 if next(t for t in reversed(r)if t)<0:g=-g
 return tuple(t//g for t in r)
def diff(x,y):return tuple(i-j for i,j in zip(x,y))
def weight(v,x):return sum(a*b for a,b in zip(v,x))
def det(a,b,c,i,j,k):
 return a[i]*(b[j]*c[k]-b[k]*c[j])-a[j]*(b[i]*c[k]-b[k]*c[i])+a[k]*(b[i]*c[j]-b[j]*c[i])
def cross(a,b,c):
 return (det(a,b,c,1,2,3),-det(a,b,c,0,2,3),det(a,b,c,0,1,3),-det(a,b,c,0,1,2))
def admissible(r):return (r[0]+r[1]+r[2]-r[3])%3==0
def checkplane(a,b,G):
 return all(any(not any(cross(a,b,e))for e in sub)for sub in G)
def allslopes(mon):
 ds=sorted(set(norm(diff(a,b))for a,b in combinations(mon,2)))
 S=[v for v in ds if admissible(v)]
 G=[{norm(diff(a,b)) for b in mon if a!=b} & set(S)for a in mon]
 assert len(ds)==len(S)==59 and not set.intersection(*G)
 basis=[tuple(int(i==j)for i in range(4))for j in range(4)]
 weak=[(a,b)for a,b in combinations(S,2)if checkplane(a,b,G)]
 assert len(weak)==6
 for a,b in weak:assert any(not any(cross(a,b,e)) for e in basis)
 directions=set()
 for a,b,c in combinations(S,3):
    u=norm(cross(a,b,c))
    if not u[3] or u[3]%3==0 or any((x+u[3])%3 for x in u[:3]):continue
    if min(Counter(weight(u,x)for x in mon).values())>=2:directions.add(u)
 return directions
def expand():
 # Expand R_1^2-R_0 R_2 independently
 R=['1 fk gk fgh','f g h fgk','fg fh gh k']
 def encode(s):return tuple(s.count(c) for c in 'fghk')
 T=Counter()
 for s in R[1].split():
    for t in R[1].split():T[encode(s+t)]+=1
 for s in R[0].split():
    for t in R[2].split():T[encode(s+t)]-=1
 y={i:n for i,n in T.items()if n}
 assert len(y)==18 and all(abs(v)==1 for v in y.values())
 return y
def obligation(v):
 # (hk)^(-2) (1-hk)^2 (1-3hk)^2, 1+g/f, or 1
 a,b,c,d=v
 if c+d==0:
    z=Counter()
    for r,s,t,u in product([0,1],repeat=4):
        i=r+s+t+u-2
        z[0,0,i,i]+=(-1)**(r+s+t+u)*3**(t+u)
    return z
 if a==b:return {(0,0,0,0):1,(-1,1,0,0):1}
 return {(0,0,0,0):1}
def check():
 Y=expand()
 V=sorted(allslopes(Y))
 assert len(V)==30
 data=Path(__file__).with_name('algebra.json').read_bytes()
 cert=json.loads(data)
 assert len(V)==len(cert)
 counts=[]
 for v,(s,b,L)in zip(V,cert):
    assert list(v)==s and isinstance(b,int) and b
    counts.append(len(L))
    d=Counter({m:b*a for m,a in obligation(v).items()})
    for t,j,x in L:
        assert type(t)is int and type(j)is int and len(x)==4 and all(type(q)is int for q in x)
        for m,y in Y.items():
            if weight(v,m)==j:
                d[tuple(a+b for a,b in zip(m,x))]+=t*y
    assert not any(d.values()),(v,d)
 print('PASS: 18 monomials, 59 directions, 6 inadmissible generating pairs, 30 lines')
 print('multipliers:',sum(counts),'max',max(counts),'SHA256',hashlib.sha256(data).hexdigest())
if __name__=='__main__':check()
