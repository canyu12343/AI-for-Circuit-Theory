"""Finite part of the projection lemma in six.md.

The four coordinates are the exponents of a,b,c,d.  All support computations
use tuples of integers and all coefficient tests use exact rational arithmetic.
No exponent bound is imposed on hypothetical circuits.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def mul(n, x):
    return tuple(n * a for a in x)


def primitive(x):
    p = next(a for a in x if a)
    g = gcd(*x) * (1 if p > 0 else -1)
    return tuple(a // g for a in x)


def mon(word):
    return tuple(word.count(t) for t in "abcd")


zero, a, b, c, d, ad, bc, bd = map(mon, ("", "a", "b", "c", "d", "ad", "bc", "bd"))
E = (zero, a, c, bd)
O = (b, d, bc, ad)
S = E + O
labels = [(zero,), (zero, a), (zero, c), (zero, a, c), E, O]
N = Counter(add(x, y) for x, y in product(E, repeat=2))
N.subtract(add(x, y) for x, y in product(O, repeat=2))
N = {x: n for x, n in N.items() if n}
assert len(N) == 14 and sum(map(abs, N.values())) == 20
assert all(mul(2, x) in N for x in S)


def direction_list():
    # Necessary if two target monomials coalesce or one projected supplied
    # translate can meet two of the eight projected doubled vertices.
    result = {primitive(sub(x, y)) for x, y in combinations(N, 2)}
    for X in (E, O):
        diffs = {sub(mul(2, x), y) for x in S for y in X}
        result.update(primitive(sub(x, y)) for x, y in combinations(diffs, 2))
    return sorted(result)


def projection(t):
    j = next(i for i, v in enumerate(t) if v)

    def key(x):
        # Kernel equal to the rational line spanned by t.
        return sub(mul(t[j], x), mul(x[j], t))

    def mandatory(X):
        counts = Counter(key(x) for x in X)
        return frozenset(x for x, w in counts.items() if w == 1), frozenset(counts)

    return key, mandatory


def covers(P, A):
    # Minimum number of translates of A covering P, ignoring coefficients.
    by_point = defaultdict(set)
    P = frozenset(P)
    for X in A:
        for v in {sub(y, x) for y in P for x in X}:
            hit = P & frozenset(add(v, x) for x in X)
            for y in hit:
                by_point[y].add(hit)

    @lru_cache(maxsize=None)
    def rec(W):
        if not W:
            return 0
        p = min(W, key=lambda x: len(by_point[x]))
        return 1 + min(rec(W - H) for H in by_point[p])

    return rec


def paired(cols):
    # Four distinct labelled translates consisting of two columns and
    # copies of these same columns at a common nonzero displacement.
    for (i, v), (j, w) in combinations(cols, 2):
        if i != j:
            continue
        rest = cols - {(i, v), (j, w)}
        delta = sub(w, v)
        if any((k, add(x, delta)) in rest for k, x in rest):
            return True
    return False


def in_span(Y, X, cols):
    # Exact linear elimination.  Coefficients in a complex solution need
    # not be rational, but consistency for rational columns is unchanged.
    rows = []

    def reduce_column(P):
        for u, Q in rows:
            if u not in P:
                continue
            ratio = Fraction(P[u], Q[u])
            for v, n in Q.items():
                P[v] = P.get(v, 0) - ratio * n
                if not P[v]:
                    del P[v]
        return P

    for i, w in sorted(cols):
        P = reduce_column({add(v, w): n for v, n in X[i].items()})
        if P:
            rows.append((min(P), P))
    return not reduce_column(dict(Y))


def search(target, inputs, limit, require_pair=False, exact=None):
    """Enumerate connected sets of labelled translates.

    Each support is described by its mandatory and possible points.
    The search first covers a missing mandatory target point, then a
    mandatory singleton obstruction outside all possible target points.
    At that singleton, every future representation needs a column.
    If neither obstruction exists, an exact minimum solution that uses
    further columns must meet the old columns or the target again.
    """
    P, Q = (frozenset(V) for V in target)
    A, Z = zip(*inputs)
    min_cover = covers(P, Z)
    seen = set()
    hits = set()
    accepted = set()

    @lru_cache(maxsize=None)
    def touching(point):
        return frozenset((i, sub(point, x))
                         for i, X in enumerate(Z) for x in X)

    @lru_cache(maxsize=None)
    def column(i, v):
        return (frozenset(add(x, v) for x in A[i]),
                frozenset(add(x, v) for x in Z[i]))

    def rec(cols):
        if cols in seen:
            return
        old = [column(i, v) for i, v in cols]
        missing = P.difference(*(X for _, X in old))
        left = limit - len(cols)
        if min_cover(missing) > left:
            return
        seen.add(cols)
        outside = Counter(x for _, X in old for x in X if x not in Q)
        lonely = {x for A0, _ in old for x in A0 if outside[x] == 1}
        if missing:
            pool = touching(min(missing))
        elif lonely:
            pool = touching(min(lonely))
        else:
            hits.add(len(cols))
            if not require_pair or len(cols) < limit or paired(cols):
                if exact is None or in_span(*exact, cols):
                    accepted.add(cols)
            if not left:
                return
            # Any disconnected remaining component gives a zero subsum.
            # A shortest solution has no such component.
            pool = frozenset().union(*(touching(x) for x in Q | set(outside)))
        if left:
            for op in pool - cols:
                rec(cols | {op})

    rec(frozenset())
    count = len(seen)
    seen.clear()
    return accepted, count, hits


def specialize(t, value):
    key, _ = projection(t)
    j = next(i for i, v in enumerate(t) if v)
    assert t[j] == 1

    def specialize_poly(H):
        F = Counter()
        for x, n in H.items():
            F[key(x)] += n * Fraction(value) ** x[j]
        return {x: n for x, n in F.items() if n}

    Y = specialize_poly(N)
    X = [specialize_poly(Counter(H)) for H in labels]
    return (set(Y), set(Y)), [(set(H), set(H)) for H in X], (Y, X)


def checked(t, value, k):
    target, inputs, exact = specialize(t, value)
    sols, states, _ = search(target, inputs, k, require_pair=True, exact=exact)
    print("specialization", t, value, "limit", k, "states", states,
          "solutions", len(sols))
    return sols


def run():
    directions = direction_list()
    histogram = Counter()
    axes = {a, b, c, d}
    tested = Counter()
    for t in directions:
        key, mandatory = projection(t)
        P, Q = target = mandatory(N)
        A = [mandatory(X) for X in labels]
        Z = [X for _, X in A]
        minimum = covers(P, Z)(P)
        histogram[minimum] += 1
        if minimum >= 6:
            continue
        if minimum == 5:
            # This also excludes every unrestricted expression of length 4.
            sol, n, _ = search(target, A, 5, require_pair=True)
            assert not sol, (t, sol)
            tested["minimum five"] += n
            continue
        if minimum == 4:
            # A doubled pair cannot suffice in any of these directions.
            sol, n, _ = search(target, A, 4, require_pair=True)
            assert not sol, (t, sol)
            tested["minimum four"] += n
            if t in axes:
                assert t in {a, c}
                continue
            if t == bd:
                # This includes unrestricted sums of at most four leaves.
                sol, n, _ = search(target, A, 5, require_pair=True)
                assert not sol, (t, sol)
                tested["bd"] += n
                continue
            assert t in {sub(a, b), sub(c, d)}
            assert covers(Q, Z)(Q) == 6
            # The two nonsingleton target fibers both vanish exactly
            # when the monomial in direction t equals +1 or -1.
            for value in (1, -1):
                assert not checked(t, value, 5)
            continue
        assert t in {b, d} and minimum == 2
        assert covers(Q, Z)(Q) == 5
        # The four nonsingleton target fibers all vanish exactly at +1,-1.
        for value in (1, -1):
            sol = checked(t, value, 4)
            # No shorter expression.  The doubled pair, if present, is E,O.
            assert len(sol) == 1
            cols = next(iter(sol))
            assert sorted(i for i, v in cols) == [4, 4, 5, 5]
            assert paired(cols)

    print("candidate directions", len(directions))
    print("minimum number of translates", sorted(histogram.items()))
    print("additional support-search states", sorted(tested.items()))
    assert len(directions) == 257
    assert histogram == {2: 2, 4: 5, 5: 19, 6: 64, 7: 147, 8: 20}
    print("All projection assertions passed.")


if __name__ == "__main__":
    run()
