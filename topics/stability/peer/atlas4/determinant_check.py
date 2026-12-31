"""Exact finite check of the determinant lemma in quadratic.md.

All ranked two-source topologies up to five gates are tested, retaining
repetitions.  No search over shifts is needed.  At gate i take its first
weight to be one and its second weight to be a new formal monomial t_i.
Every specialization to Laurent monomial weights sends exponent vectors
through a linear map, then possibly cancels terms.  Thus support dimensions
computed here are upper bounds for arbitrary shifts and nonzero scalars.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def difference(u, v):
    return tuple(x - y for x, y in zip(u, v))


def dimension(support):
    """Affine dimension by fraction-free integer elimination."""
    if not support:
        return -1
    origin = next(iter(support))
    pivots = []
    for point in support:
        row = difference(point, origin)
        for i, pivot in pivots:
            if row[i]:
                row = tuple(x * pivot[i] - row[i] * y for x, y in zip(row, pivot))
        if any(row):
            i = next(j for j, x in enumerate(row) if x)
            pivots.append((i, row))
    return len(pivots)


def determinant_support(left, right):
    a, b = left
    c, d = right
    values = Counter(add(x, y) for x, y in product(a, d))
    values.subtract(add(x, y) for x, y in product(b, c))
    return [point for point, coefficient in values.items() if coefficient]


def check(g):
    stars = [list(combinations_with_replacement(range(2 + i), 2)) for i in range(g)]
    total = Counter()
    ordered = Counter()
    zero = (0,) * g
    axes = [tuple(int(i == j) for i in range(g)) for j in range(g)]
    for tree in product(*stars):
        ways = 1 << sum(a != b for a, b in tree)

        def mark(name):
            total[name] += 1
            ordered[name] += ways

        mark("all")
        used = [0, 0]
        common = [0, 0]
        vectors = [([zero], []), ([], [zero])]
        for i, (a, b) in enumerate(tree):
            used.append(used[a] | used[b] | (1 << i))
            common.append((common[a] & common[b]) | (1 << i))
            vectors.append(
                tuple(left + [add(pt, axes[i]) for pt in right]
                      for left, right in zip(vectors[a], vectors[b]))
            )
        if used[-1] != (1 << g) - 1 or common[-1] != (1 << (g - 1)):
            continue
        mark("used_no_common")
        out = vectors[-1]
        if any(dimension(side) < 3 for side in out):
            continue
        mark("both_ge3")
        if g < 3:
            raise AssertionError(tree)
        if dimension(determinant_support(vectors[2], out)) < 3:
            continue
        mark("first_ge3")
        if dimension(determinant_support(vectors[3], out)) < 3:
            continue
        mark("survivors")
        raise AssertionError((tree, vectors))
    assert ordered["all"] == factorial(g + 1) ** 2
    if g == 5:
        assert total["all"] == 56700 and total["used_no_common"] == 2904
    print(f"{g}", end="")
    for key in ["all", "used_no_common", "both_ge3", "first_ge3", "survivors"]:
        print(f"  {total[key]:5d}/{ordered[key]:6d}", end="")
    print()


if __name__ == "__main__":
    print("g   all           used_no_common both_ge3      first_ge3     survivors")
    for n in range(1, 6):
        check(n)
    print("Unordered/ordered port counts. All assertions passed.")
