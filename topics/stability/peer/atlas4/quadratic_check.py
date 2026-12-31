"""Independent sparse-polynomial checks of the quadratic example.

All calculations use exact integers and exponent vectors.  The large
integer values of the targets themselves need never be materialized.
"""

from collections import Counter
from itertools import combinations

n = 10
zero = (0,) * n
one = {zero: 1}
axes = [tuple(int(j == i) for j in range(n)) for i in range(n)]
a, b, c, d, *h = [{p: 1} for p in axes]
inv_b = {tuple(-x for x in axes[1]): 1}


def plus(*parts):
    out = Counter()
    for part in parts:
        out.update(part)
    return {v: s for v, s in out.items() if s}


def scale(k, f):
    return {v: k * s for v, s in f.items() if s and k}


def minus(x, y):
    return plus(x, scale(-1, y))


def times(*parts):
    out = one
    for f in parts:
        terms = Counter()
        for u, s in out.items():
            for v, t in f.items():
                terms[tuple(x + y for x, y in zip(u, v))] += s * t
        out = {u: s for u, s in terms.items() if s}
    return out


def mass(f):
    return sum(abs(s) for s in f.values())


def dot(v, w):
    return sum(x * y for x, y in zip(v, w))


def square(f):
    return times(f, f)


L, M, D = plus(one, a), plus(one, c), plus(one, a, c)
E, G = plus(D, times(b, d)), plus(M, times(d, inv_b, L))
O = times(b, G)
P = plus(times(plus(one, b), plus(one, c, d)), times(a, plus(one, d)))
Pm = plus(times(minus(one, b), minus(plus(one, c), d)), times(a, minus(one, d)))
assert P == plus(E, O) and Pm == minus(E, O)
N = minus(square(E), square(O))
assert N == times(P, Pm) and mass(N) == 20
targets = [L, M, D, E, G]
A, Q = E, G
for marker in h:
    A = plus(A, times(marker, E))
    Q = plus(Q, times(marker, G))
    targets.extend([A, Q])
H = plus(one, *h)
T = times(H, N)
targets.append(T)
assert len(targets) == 18
assert max(map(mass, targets[:-1])) == 28
assert mass(T) == 140
assert max(max(v) for f in targets for v in f) == 2
assert min(min(v) for f in targets for v in f) == -1

# Actual upper-bound circuits.
F = minus(A, times(b, Q))
J = plus(F, times(b, F))
I = plus(J, times(a, F))
V = plus(I, times(d, I))
assert plus(V, times(c, J)) == T
J0, J1 = minus(A, times(b, b, Q)), minus(A, Q)
I0, I1 = plus(J0, times(a, A)), minus(J1, times(a, Q))
V0 = plus(I0, times(b, d, I1))
assert plus(V0, times(c, J0)) == T
assert plus(J0, times(b, J1)) == J and plus(I0, times(b, I1)) == I

# The first weight is twice the Z-degree.  The second is the binary
# exponent of the coefficient before like-degree terms are collected.
B, K = 10001, 20000
small_mass = [2, B**2, 2 * B, B**3] + [2 * B**i for i in range(4, 10)]
small_degree = [0, 1, 0, 1] + [0] * 6
coeff = [K, 0, K * B, K * B**2] + [K * B**i for i in range(3, 9)]
assert 2 * 7 * 216 * 3 < B and 7 * 216 * 10 < K
for name, wt, coeffs in [
    ("bounded mass", small_mass, zero),
    ("degree two", small_degree, coeff),
]:
    allpoints = set().union(*(set(f) for f in targets + [one]))
    signatures = {v: (dot(v, wt), dot(v, coeffs)) for v in allpoints}
    assert len(set(signatures.values())) == len(allpoints)
    assert all(y % 2 == 0 and y >= 0 and z >= 0 for y, z in signatures.values())
    for f in targets:
        assert f[zero] == 1
        assert f[max(f, key=signatures.get)] > 0
    for left, right in combinations(targets + [one], 2):
        assert left != right
    maxdeg = max(y for y, _ in signatures.values()) // 2
    if name == "degree two":
        assert maxdeg == 2
    print(name, "max degree", maxdeg, "distinct exponent vectors", len(allpoints))

# Parameterization of E=O=0 with denominator d-b.
den = minus(d, b)
aa = times(d, minus(square(b), one))
cc = times(b, minus(one, square(d)))
assert not plus(times(den, plus(one, times(b, d))), aa, cc)
assert not plus(times(den, plus(b, d)), times(d, aa), times(b, cc))

# Verify rank five for the six Jacobian minors after clearing denominators.
# Multiply row a by (b^2-1)(d-b) and row c by (d^2-1)(d-b).
b1 = minus(square(b), one)
d1 = minus(square(d), one)
ra, rc = times(b1, den), times(d1, den)
J = [
    (plus(scale(2, times(square(b), den)), times(b, b1)), scale(-1, times(b, b1))),
    (one, {}),
    (times(d, d1), minus(scale(2, times(square(d), den)), times(d, d1))),
    ({}, one),
]
minor = []
for i, j in combinations(range(4), 2):
    w = minus(times(J[i][0], J[j][1]), times(J[i][1], J[j][0]))
    if 0 not in (i, j):
        w = times(w, ra)
    if 2 not in (i, j):
        w = times(w, rc)
    minor.append(w)
assert not minus(plus(minor[0], minor[4]), minor[5])
basis = []
for v in sorted(set().union(*(set(f) for f in minor))):
    row = [f.get(v, 0) for f in minor]
    for p, old in basis:
        row = [x * old[p] - row[p] * y for x, y in zip(row, old)]
    if any(row):
        basis.append((next(j for j, value in enumerate(row) if value), row))
assert len(basis) == 5
print("Targets", len(targets), "formal masses", [mass(f) for f in targets])
print("Support size of N", len(N), "mass", mass(N))
print("Jacobian minor rank", len(basis), "relation M_ab + M_bd - M_cd = 0")
print("Both upper circuits and all assertions passed.")
