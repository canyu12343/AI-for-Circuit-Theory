"""Exact identities and residue inputs for quartic.md."""
from math import gcd
from four_check import plus, shifted, times, square, specialize, verify_header

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
# X has degree 1 here. The original parameter is Y=X^2.
one = {0:1}
H = {0:1, 2:-2}
J = plus({0:16}, shifted(H,0,-1))
K = plus(J,{0:-4})
assert J == {0:15,2:2} and K == {0:11,2:2}
R = {0:3,2:-2}
T = times(R,plus(square(K), shifted(square(H),2,-4)))
assert T == {0:363,2:-122,4:-20,6:-88,8:32}
assert all(gcd(*Q.values())==1 for Q in (H,J,K,T))

F = plus(K,shifted(H,1,-2))
G = plus(shifted(F,3),shifted(F,0,-2))
L = plus(shifted(G,1,4), shifted(F,0,-1))
M = plus(shifted(L,1,2),shifted(L,0,-1))
assert plus(M,shifted(G,0,-16)) == T

U = plus(K,shifted(H,2,4))
V = plus(U,shifted(U,2,-2))
W = plus(shifted(K,0,8),shifted(K,0,4))
Q = plus(W,shifted(V,0,-1))
D = plus(shifted(Q,0,2),Q)
assert plus(D,shifted(Q,2,-2)) == T

masses = [sum(map(abs,P.values())) for P in (H,J,K,T)]
assert masses == [3,17,13,625]
assert 32*max(masses[:3])+masses[-1]==1169<2**11
assert 7*48*10==3360
print("Masses",masses)
for r in range(4,12):
    h,j,c,t = [specialize(P,2**r) for P in (H,J,K,T)]
    assert 1 < -h < c < j < t and all(v%2 for v in (h,j,c,t))

modulus = (2**61+1)//3
G = {pow(2,i,modulus) for i in range(122)}
assert len(G)==122 and modulus-1 in G
for k in (11,12):
    for q in range(1,49):
        assert {(k+2*q*b)%122 for b in range(61)}==set(range(k%2,122,2))
    raw = [specialize(P,2**k)%modulus for P in (one,H,J,K,T)]
    leaves = {0}|{v*x%modulus for v in raw[:-1] for x in G}
    pairs = {(x+y)%modulus for x in leaves for y in leaves}
    assert all(gcd(x,modulus)==1 for x in pairs if x)
    print("k",k,"labels and target",raw,"singles",len(leaves),"pairs",len(pairs))
verify_header()
print("All assertions passed.")
