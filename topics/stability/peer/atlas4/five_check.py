"""Exact sparse-polynomial checks for five.md.

All exponents are pairs (power of u, power of X), where X^2=Z.
The large evaluated integer polynomials need never be materialized.
"""

from collections import Counter
from itertools import combinations


def nz(F):
    return {p: w for p, w in F.items() if w}


def add(*parts):
    z = Counter()
    for F in parts:
        z.update(F)
    return nz(z)


def shift(F, i=0, j=0, sign=1):
    return {(a + i, b + j): sign * w for (a, b), w in F.items()}


def minus(F, G):
    return add(F, shift(G, sign=-1))


def mul(F, G):
    return add(*(shift(F, i, j, w) for (i, j), w in G.items()))


def sq(F):
    return mul(F, F)


def mass(F):
    return sum(map(abs, F.values()))


one = {(0, 0): 1}
u = shift(one, 1)
R2 = add(one, u)
R4 = add(R2, shift(R2, 2))
C = minus(shift(R2, 4), one)
A = add(one, shift(R4, 6, 2))
S = minus(sq(A), shift(sq(C), 0, 2))
T = minus(shift(S, 1), S)
targets = [R2, R4, C, A, T]
assert all(x != y for x, y in combinations(targets + [one], 2))

F = add(A, shift(C, 0, 1))
J = add(F, shift(F, 6, 1))
I = minus(J, shift(F, 1))
Q = add(I, shift(I, 0, -1))
assert shift(minus(shift(J, 4), Q), 0, 1) == T

J0 = add(A, shift(C, 6, 2))
J1 = add(C, shift(A, 6))
I0 = minus(J0, shift(A, 1))
I1 = minus(J1, shift(C, 1))
assert add(J0, shift(J1, 0, 1)) == J
assert add(I0, shift(I1, 0, 1)) == I
assert minus(shift(J1, 4, 2), add(I0, shift(I1, 0, 2))) == T

# Change variables to V=u^6 X^2.
def change(F):
    assert all(j % 2 == 0 for i, j in F)
    return {(i - 3 * j, j // 2): w for (i, j), w in F.items()}


pts = set().union(*(set(change(F)) for F in targets))
assert min(i for i, j in pts) == -6 and max(i for i, j in pts) == 7
assert min(j for i, j in pts) == 0 and max(j for i, j in pts) == 2
assert all(F.get((0, 0), 0) % 2 for F in targets)
assert all(F[max(F, key=lambda t: (t[1], t[0]))] > 0 for F in targets)
assert list(map(mass, targets)) == [2, 4, 3, 5, 18]
assert mass(T) + (1 << 5) * mass(A) == 178
print("Formal masses", list(map(mass, targets)))
print("Two upper circuits, distinct labels, exponent ranges and parity verified")

# Confirm the modular test's signs by a second representation.
from five_small import S as small_S, T as small_T, symbols, pitch


def reduce_odd(F, sign=1):
    return {i + j * pitch: (1 if w * sign * (-1) ** j % 3 == 1 else -1)
            for (i, j), w in change(F).items() if w % 3}


assert reduce_odd(S) == small_S and reduce_odd(T, -1) == small_T
assert [reduce_odd(X) for X in (one, R2, R4, A)] == symbols[:4]
assert reduce_odd(C, -1) == symbols[4]
assert next(i for i in range(1, 53) if pow(3, i, 53) == 1) == 52
assert 7 * 48 * 7 == 2352 < 2400
assert 7 * 48 * 13 * 2400 + 2352 == 10485552
print("Signs modulo 3, multiplicative order 52 and lifting constants verified")
