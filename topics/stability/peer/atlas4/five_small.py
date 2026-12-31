"""Exact small-support checks for the five-target example.

Use the integer coordinates (u exponent, v exponent), packed in one
integer i + 256*j only for the depth-eight search.  The projection test
uses ordinary pairs.  The two expressions are computed over F_3.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations


def red(P):
    return {x: (1 if y % 3 == 1 else -1) for x, y in P.items() if y % 3}


def add(*args):
    R = Counter()
    for P in args:
        R.update(P)
    return red(R)


def shifted(P, k, c=1):
    return {x + k: c * y for x, y in P.items()}


def product(P, Q):
    return add(*(shifted(P, x, y) for x, y in Q.items()))


def square(P):
    return product(P, P)


pitch = 256
R2 = {0: 1, 1: 1}
R4 = {i: 1 for i in range(4)}
A = add({0: 1}, shifted(R4, pitch, -1))
B = {0: 1, 4: -1, 5: -1}
symbols = [{0: 1}, R2, R4, A, B]
S = add(square(A), shifted(square(B), pitch - 6))
T = product({0: 1, 1: -1}, S)
assert (len(S), len(T)) == (13, 17)


def search(target):
    # All input exponents along u are between 0 and 5.  Starting at
    # target exponents [-6,7], eight contacts can reach only [-46,47].
    # In particular the packing is injective, also for differences.
    @lru_cache(maxsize=None)
    def choices(p):
        result = []
        for i, X in enumerate(symbols):
            for x in X:
                v = p - x
                M = shifted(X, v)
                assert all(abs((w + 128) % 256 - 128) <= 47 for w in M)
                result.append((i, v, frozenset(M), tuple(M.items())))
        return tuple(result)

    @lru_cache(maxsize=60000)
    def cover(W, n):
        if not W:
            return True
        if len(W) > 5 * n:
            return False
        return any(cover(W - U, n - 1) for _, _, U, _ in choices(min(W)))

    seen = set()
    answers = set()

    def visit(P, cols):
        if not P:
            answers.add(cols)
            return
        n = 8 - len(cols)
        W = frozenset(P)
        if cols in seen or not cover(W, n):
            return
        seen.add(cols)
        for i, v, U, C in choices(min(W)):
            if not cover(W - U, n - 1):
                continue
            if (i, v, 1) in cols or (i, v, -1) in cols:
                continue
            for sign in (1, -1):
                Q = dict(P)
                for x, y in C:
                    new = (Q.get(x, 0) - sign * y) % 3
                    if new:
                        Q[x] = 1 if new == 1 else -1
                    else:
                        Q.pop(x, None)
                visit(Q, cols | {(i, v, sign)})

    visit(target, frozenset())
    print("nonterminal sets", len(seen), "solutions by length",
          sorted(Counter(map(len, answers)).items()))
    cover.cache_clear()
    seen.clear()
    return answers


def compressible(cols, k):
    """Test repeated binary additions among occurrences.

    Singleton uses can be left to the end.  A repeated gate with no
    repeated descendant in the unfolded dependency tree must take two
    raw symbols.  Choose all of its disjoint, translated occurrences.
    """
    if len(cols) <= k + 1:
        return True
    if len(cols) > 2 ** k:
        return False
    groups = defaultdict(list)
    for x, y in combinations(sorted(cols), 2):
        i, v, s = x
        j, w, t = y
        groups[i, j, w - v, s * t].append((x, y))
    for L in groups.values():
        for m in range(2, min(len(L), len(cols) // 2) + 1):
            for pairs in combinations(L, m):
                used = {x for P in pairs for x in P}
                if len(used) != 2 * m:
                    continue
                made = {(10 + k, x[1], x[2]) for x, _ in pairs}
                if len(made) != m:
                    continue
                if compressible((cols - used) | made, k - 1):
                    return True
    return False


def pair(x):
    j, i = divmod(x + 128, pitch)
    return i - 128, j


def fold(P, d, e, sign, offset=(0, 0)):
    """Set u^d v^e equal to sign in the group algebra."""
    R = Counter()
    for z, c in P.items():
        x, y = pair(z)
        x += offset[0]
        y += offset[1]
        q = y // e if e else x // d
        R[x - q * d, y - q * e] += -c if sign < 0 and q % 2 else c
    return red(R)


def one_unmatched(target):
    out = []
    for e in range(4):
        for d in range(1 if e == 0 else -18, 19):
            for sign in (1, -1):
                args = (d, e, sign)
                Z = fold(target, *args)
                for i, X in enumerate(symbols):
                    Y = fold(X, *args)
                    if len(Y) != len(Z):
                        continue
                    if not Y:
                        out.append((args, i))
                        continue
                    x, y = min(Z)
                    for u, v in Y:
                        C = fold(X, *args, offset=(x - u, y - v))
                        if C == Z or C == {z: -c for z, c in Z.items()}:
                            out.append((args, i))
                            break
    print("projected singletons", out)
    assert not out


if __name__ == "__main__":
    for name, H, k, n in (("S", S, 4, 19), ("T", T, 5, 7)):
        print("Testing", name)
        W = search(H)
        assert len(W) == n
        assert all(len(V) == 8 for V in W)
        assert not any(compressible(V, k) for V in W)
        print("No compression to", k, "gates")
        one_unmatched(H)
    print("All small-support assertions passed.")
