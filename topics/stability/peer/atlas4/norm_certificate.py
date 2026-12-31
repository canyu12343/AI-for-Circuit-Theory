"""Finite arithmetic checks in the four-helper specialization argument.

Every witness is a formal identity with power-of-two shifts in Y. The check
uses only integers and the standard library. Run without -O.
"""

from functools import lru_cache
from math import gcd


@lru_cache(None)
def w(n):
    """Minimum number of signed powers of two adding to the integer n."""
    if n < 0:
        return w(-n)
    if n <= 1:
        return n
    if n % 2 == 0:
        return w(n // 2)
    return 1 + min(w((n - 1) // 2), w((n + 1) // 2))


@lru_cache(None)
def old_weights(b):
    """Only upper bounds are needed for this additional label."""
    leaves = {u << i for u in [-1, 1, -b, b] for i in range(13)}
    costs = {0: 0}
    for k in range(1, 5):
        for x in [x for x, t in costs.items() if t == k - 1]:
            for y in leaves:
                if abs(x + y) <= 2048:
                    costs.setdefault(x + y, k)
    return costs


def wb(n, b):
    if n == 0:
        return 0
    n = abs(n)
    n //= n & -n
    return min(w(n), old_weights(b).get(n, 1000))


def quadratic_cases():
    """h q ((a + sign c 2^k Y)^2 - b^2 Y), with ha + sign hc 2^k Y, hb old."""
    small = range(1, 14, 2)
    for a in small:
        for c in range(a, 14, 2):
            for b in small:
                if gcd(a, b, c) != 1:
                    continue
                for m in range(8):
                    for n in range(m % 2, 8, 2):
                        ends = (a*a << m) + (c*c << n)
                        if ends > 169:
                            continue
                        for p in range(8):
                            k = (m+n)//2 - p
                            for sign in [-1, 1]:
                                mass = ends + abs((sign*a*c << ((m+n)//2+1)) - (b*b << p))
                                for q in range(1, 169//mass + 1, 2):
                                    if w(q) + w(a) + w(b) + w(c) <= 7:
                                        continue
                                    if w(q*a) + w(q*b) + w(q*c) <= 6:
                                        continue
                                    for h in range(1, 169//(mass*q) + 1, 2):
                                        yield h, q, a, b, c, k, sign


# (q,a,b,c,k) -> (x,y), applied to U = a + c 2^k Y.
XY = {
    (1, 3, 11,  5,  0): ( 0, -1),
    (1, 3, 11,  5,  1): (-8,  5),
    (1, 3, 11,  5,  2): ( 0, -1),
    (1, 3, 11,  7,  0): (-8,  7),
    (1, 3, 11,  9,  0): (-8,  9),
    (1, 3, 11,  9,  1): ( 0, -4),
    (1, 3,  3, 11, -2): ( 3, -1),
    (1, 3,  3, 11, -3): (-1, -1),
    (1, 3,  5, 11, -1): ( 0,  0),
    (1, 3,  5, 11, -2): (-2, -4),
    (1, 3,  7, 11,  0): ( 3,  0),
    (1, 3,  7, 11, -1): ( 0,  0),
    (1, 3,  9, 11,  0): ( 0, -5),
    (1, 3, 11, 11,  1): ( 0,  0),
    (1, 5, 11,  7,  0): (-8,  1),
    (1, 5, 11,  7,  1): ( 5, -4),
    (1, 5, 11,  9,  0): (-8,  9),
    (1, 5,  5, 11, -2): ( 0,  0),
    (1, 5,  7, 11, -1): ( 0,  0),
    (1, 5, 11, 11,  0): (-1,  0),
    (1, 7, 11,  9,  0): (-4,  9),
    (3, 3,  7,  5,  0): ( 2, 15),
    (11, 1, 3,  3,  0): (-1,-32),
}


def verify_quadratic():
    cases = set(quadratic_cases())
    used = set()
    for h, q, a, b, c, k, sign in cases:
        assert h == 1
        if a == c:
            # One gate for (1+sign 2^k Y) U. Then use qa and qb.
            assert w(q*a) + w(q*b) <= 5
            continue
        assert sign == 1
        key = q, a, b, c, k
        if key == (1, 3, 11, 7, 1):
            # T = (14 Y - 8) U + 33 (1 + Y). Make 33 once.
            assert (9, 6*14 - 121, 14**2) == (-8*3 + 33, 14*3 - 8*14 + 33, 14**2)
            assert 1 + (w(14)+w(8)+2-1) <= 5
            continue
        if key == (13, 1, 3, 3, 0):
            # T = 13 (1 - 3 Y + 9 Y^2). Make 9 from 3 in one gate.
            assert (1, 2*1*3 - 3**2, 3**2) == (1, -3, 9)
            assert 1 + 2 + w(13)-1 <= 5
            continue
        used.add(key)
        x, y = XY[key]
        # T - (x + y 2^k Y) U = u + v Y / 2^max(0,-k) + z (2^k Y)^2.
        u = a * (q*a - x)
        v = ((2*q*a*c - c*x - a*y) << max(0, k)) - (q*b*b << max(0, -k))
        z = c * (q*c - y)
        assert w(x)+w(y)+wb(u,b)+wb(v,b)+wb(z,b) <= 6
    assert used == set(XY)
    print("quadratic   distinct exceptional tuples, table rows =", len(cases), len(used))


def verify_linear():
    """h (a^2 - b^2 Y) (r + sign s 2^k Y), with ha, hb old."""
    cases = set()
    for a in range(1, 14, 2):
        for b in range(a, 14, 2):
            if gcd(a,b) != 1:
                continue
            for r in range(1, 169//(a*a) + 1, 2):
                for s in range(1, 169//(b*b) + 1, 2):
                    if w(a)+w(b)+w(r)+w(s) <= 7:
                        continue
                    if w(a*r)+w(a*s)+w(b*r)+w(b*s) >= 10:
                        continue
                    for m in range(8):
                        for n in range(8):
                            ends = (a*a*r << m) + (b*b*s << n)
                            if ends > 169:
                                continue
                            for p in range(m+n+1):
                                # Use the sign giving the smaller mass, and h=1.
                                mass = ends + abs((a*a*s << p) - (b*b*r << (m+n-p)))
                                if mass <= 169:
                                    cases.add((a,b,r,s))
    print("linear      exceptional tuples =", sorted(cases))
    assert cases == {(1,3,3,11), (1,3,5,11), (1,3,11,3), (1,3,11,5), (3,5,3,3)}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required.")
    verify_quadratic()
    verify_linear()
