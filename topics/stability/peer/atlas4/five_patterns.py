"""Exhaust normalized path masks and verify the coefficient table for five.md."""

from collections import Counter
from itertools import combinations, permutations, product

from six_topology import useful_diagrams, sub, directions, translates

# Coordinates correspond to the three free signed monomial ratios a,b,c.
def poly(terms):
    return tuple((w.count("a"), w.count("b") - w.count("B"), w.count("c"))
                 for w in terms.split())


I = poly("1")
A = poly("1 a")
B = poly("1 b")
H = poly("1 a b")
J = poly("1 a b c")
K = poly("1 a b ab")
M = poly("1 a b ab c")
table = [
    (J, J, I),
    (J, J, A),
    (M, M, I),
    (J, J, H),
    (M, M, A),
    (M, M, poly("1 a cB")),
    (poly("1 a b ab c ac"), poly("1 a b ab c ac"), B),
    (M, M, K),
    (H, H, A, I),
    (K, K, I, I),
    (H, H, H, I),
    (H, H, A, A),
    (H, H, H, A),
]


def profile(rows):
    return sorted(map(len, rows))


def match(rows, formulas):
    if profile(rows) != profile(formulas):
        return False
    d = 6 - len(rows)
    origin = (0, 0, 0)
    units = {tuple(int(i == j) for i in range(3)) for j in range(d)}
    assert {origin} | units <= set(formulas[0])
    assert all(not any(u[d:]) for X in formulas for u in X)
    actual = sorted(translates(R) for R in rows)
    for R in rows:
        if len(R) != len(formulas[0]):
            continue
        for base, *points in permutations(R, d + 1):
            vectors = [sub(x, base) for x in points]

            def image(u):
                return tuple(sum(u[i] * vectors[i][j] for i in range(d))
                             for j in range(5))

            if sorted(translates([image(x) for x in X]) for X in formulas) == actual:
                return True
    return False


if __name__ == "__main__":
    counts = Counter()
    other = Counter()
    for k in (4, 5):
        for T, R in useful_diagrams(k):
            ell = sum(map(len, R))
            if ell < 8:
                continue
            if ell == 8:
                other[k, "eight"] += 1
                continue
            pairs = max(directions(R).values())
            if ell - 2 * pairs == 1:
                if ell > 13:
                    assert ell == 17 and profile(R) == [1, 8, 8]
                    generators = [u for u, n in directions(R).items() if n == 8]
                    assert len(generators) == 3
                    cube = [tuple(sum(e * d[i] for e, d in zip(bits, generators))
                                  for i in range(k))
                            for bits in product((0, 1), repeat=3)]
                    assert len(set(cube)) == 8
                    assert all(translates(X) == translates(cube) for X in R if len(X) == 8)
                other[k, "one unmatched"] += 1
                continue
            matches = [i for i, H0 in enumerate(table, 1) if match(R, H0)]
            assert k == 5 and len(matches) == 1, (T, R, matches)
            counts[matches[0]] += 1
    print("Formula table counts", sorted(counts.items()))
    print("Other diagrams", sorted(other.items()))
    print("All coefficient-table assertions passed.")
