"""Exhaust all small normalized circuit shapes for six.md.

Zero at a parent slot means a new supplied port.  Positive integers point
to earlier gates.  A port has no assigned symbol.  It may later share its
symbol with any other port.
"""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def translates(X):
    """Translate a set of path masks to start at its lexicographic minimum."""
    h = min(X)
    return tuple(sorted(sub(x, h) for x in X))


def useful_diagrams(k):
    for T in product(*(combinations_with_replacement(range(i), 2)
                       for i in range(1, k + 1))):
        used = [set()]
        common = [set()]
        for i, (x, y) in enumerate(T, start=1):
            used.append((used[x] | used[y]) | {i})
            common.append((common[x] & common[y]) | {i})
        if len(used[k]) != k or len(common[k]) != 1:
            continue
        R = defaultdict(list)

        def unfold(gate, mask):
            for side, parent in enumerate(T[gate - 1]):
                branch = mask[:gate - 1] + (side,) + mask[gate:]
                if parent == 0:
                    R[(gate, side)].append(branch)
                else:
                    unfold(parent, branch)

        unfold(k, (0,) * k)
        assert len({x for X in R.values() for x in X}) == sum(map(len, R.values()))
        yield T, list(R.values())


def directions(R):
    pairs = Counter()
    for X in R:
        for x, y in combinations(X, 2):
            pairs[sub(max(x, y), min(x, y))] += 1
    return pairs


def check(k):
    n = 0
    rows = Counter()
    details = Counter()
    for T, R in useful_diagrams(k):
        ell = sum(map(len, R))
        if ell < 8:
            continue
        n += 1
        profile = tuple(sorted(map(len, R)))
        if ell == 8:
            if k == 4:
                assert profile == (2, 3, 3)
            else:
                assert k == 5 and profile in {
                    (1, 1, 3, 3), (2, 2, 2, 2), (1, 1, 2, 2, 2)
                }
                if len(R) == 5:
                    assert len(directions(R)) == 1
            rows["eight"] += 1
            details["eight", profile] += 1
            continue

        pair_counts = directions(R)
        small = {d: c for d, c in pair_counts.items() if ell - 2 * c <= 3}
        if small:
            c = max(small.values())
            reduced = ell - c
            if reduced <= 7:
                key = "short"
            elif reduced == 8:
                assert k == 5 and len(R) == 3
                key = "eight after pairing"
            else:
                assert k == 5 and ell == 17 and len(small) >= 2
                # Different lex-positive nonzero {-1,0,1}-vectors cannot
                # be rational multiples of each other.
                key = "two directions"
            rows[key] += 1
            details[key, profile] += 1
            continue

        assert k == 5
        assert profile in {(1, 3, 3, 3), (1, 4, 4), (2, 4, 4), (3, 4, 4)}
        # The long rows are translates of one set.  The short row is a
        # translate of a subset of this set.
        masks = sorted((translates(X) for X in R), key=len)
        assert all(X == masks[-1] for X in masks[1:])
        assert any(translates(H) == masks[0]
                   for H in combinations(masks[-1], len(masks[0])))
        rows["remaining"] += 1
        details["remaining", profile] += 1

    print("gates", k, "useful diagrams with no common gate and >=8 leaves", n)
    for name in sorted(rows):
        print(" ", name, rows[name])
        for (key, profile), count in sorted(details.items()):
            if key == name:
                print("    ", profile, count)
    assert n == {1: 0, 2: 0, 3: 0, 4: 4, 5: 161}[k]


if __name__ == "__main__":
    for g in range(1, 6):
        check(g)
    print("All topology assertions passed.")
