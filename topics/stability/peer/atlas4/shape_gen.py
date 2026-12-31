from itertools import product,combinations_with_replacement,permutations
from collections import Counter,defaultdict
def shapes(n):
 for T in product(*(combinations_with_replacement(range(i),2) for i in range(1,n+1))):
  used=set(); R=defaultdict(list); common=[set()]
  for i,(a,b) in enumerate(T,1):
   used.update((a,b));common.append((common[a]&common[b])|{i})
  if len(used)!=n:continue
  incoming=set();weights={}
  for i in range(n-1,-1,-1):
   for j,t in enumerate(T[i]):
    if t==0:continue
    if t in incoming:weights[i,j]=1<<len(weights)
    incoming.add(t)
  def rec(i,p):
   for j,t in enumerate(T[i]):
    if t==0:R[i,j].append(p)
    else:rec(t-1,p+weights.get((i,j),0))
  rec(n-1,0)
  assert len(R)+len(weights)==n+1
  assert all(len(X)==len(set(X)) for X in R.values())
  yield T,[set(X) for X in R.values()],len(common[n])>1
def canon(R,m):
 out=[]
 for perm in permutations(range(m)):
  lookup=[sum((1<<j) for j in range(m) if k>>perm[j]&1) for k in range(1<<m)]
  for mask in range(1<<m):
   Y=[]
   for X in R:
    A=[lookup[x]^mask for x in X]
    inter=A[0]
    for a in A:inter&=a
    Y.append(tuple(sorted(a-inter for a in A)))
   y=tuple(sorted(Y,key=lambda a:(-len(a),a)))
   out.append(y)
 return min(out)

def coeffs(S):
 # Return repeated first pair, then remaining rows.
 L=next(r for r in S if S.count(r)>=2)
 V=list(S);V.remove(L);V.remove(L)
 return [L,L]+V
def create(n):
 C=Counter()
 for T,R,h in shapes(n):
  S=canon(R,n+1-len(R))
  C[len(R),h,S]+=1
 print("constexpr Shape cases"+str(n)+"[]={")
 for i,((j,h,S),k) in enumerate(sorted(C.items(),key=lambda kv:(-kv[0][0],kv[0][1],sum(map(len,kv[0][2])),kv[0][2])),1):
  S=coeffs(S)
  tags=[sum(1<<x for x in row) for row in S]
  print(" {%d,%d,%d,%d,%d,%d,{%s}},"%(n,i,j,n+1-j,h,k,','.join(map(str,tags))))
 print("};")
for n in (4,5):create(n)
