"""Check the finite forms, level counts and modular claim in minimum.md."""

from collections import Counter
from itertools import combinations, product
from six_topology import useful_diagrams, sub, translates


def all_masks(k):
    # No common gate is the case without any earlier exposed factor.
    for T, R in useful_diagrams(k):
        masks = frozenset(x for X in R for x in X)
        yield T, masks


def paired(mask, n):
    for delta in {sub(max(x, y), min(x, y)) for x, y in combinations(mask, 2)}:
        matched = [x for x in mask if sub(x, delta) in mask]
        if len(matched) == n:
            return matched


def check_shapes():
    assert max(len(X) for _, X in all_masks(3)) == 5
    counts = Counter()
    for T, X in all_masks(4):
        if len(X) < 7:
            continue
        assert 7 <= len(X) <= 9
        if len(X) == 7:
            assert paired(X, 3)
            counts["binomial times trinomial plus a term"] += 1
        elif len(X) == 8:
            # A three-by-three grid with one corner omitted.
            def grids():
                for U in combinations(X, 3):
                    rest = X - set(U)
                    for V in combinations(rest, 3):
                        if translates(U) != translates(V):
                            continue
                        W = rest - set(V)
                        if any(translates(W) == translates(P)
                               for P in combinations(U, 2)):
                            yield True
            assert any(grids())
            counts["grid minus one"] += 1
        else:
            R = paired(X, 4)
            assert R and paired(R, 2)
            counts["three binomials plus a term"] += 1
    print("Four-gate patterns without common earlier gate", sorted(counts.items()))
    # A remaining common gate that is neither first nor penultimate can
    # only be the second.  With no common first it uses one first gate
    # and one root, giving a trinomial.  Its two-gate quotient without a
    # common gate has at most three leaves, hence exactly three to reach 7.


def check_levels():
    table = {}
    for m in (0, -2):
        for i, j, k, l in product(range(m, m + 4), repeat=4):
            if i % 2 or j % 2 or not k % 2 or not l % 2:
                continue
            if (i, k) > (j, l):
                continue
            h = Counter((0, i, j, k + l, k, l, k + j, l + i))
            if set(h) == set(range(m, m + 4)):
                table[i, j, k, l] = tuple(h[q] for q in range(m, m + 4))
    assert table == {
        (0, 2, 1, 1): (2, 3, 2, 1),
        (2, 2, 1, 1): (1, 2, 3, 2),
        (-2, 0, -1, 1): (1, 3, 3, 1),
    }
    print("Odd-span grid levels", table)


def check_irreducibility():
    B, K, p = 10001, 20000, 19
    a, c, u = [pow(2, K * B**j, p) for j in range(3)]
    D, G = (1 + a + c) % p, (1 + c + u * (1 + a)) % p
    discriminant = ((2 * D * u - G**2) ** 2 - 4 * (D * u) ** 2) % p
    assert (a, c, u, D, G, discriminant) == (4, 16, 9, 2, 5, 3)
    assert all((j * j) % p != discriminant for j in range(p))
    assert all(((D + u * j)**2 - G**2 * j) % p for j in range(p))
    print("Quadratic mod 19 has no roots, discriminant", discriminant)




def check_span_two():
    degrees = set()
    for m in (-2, -1, 0):
        for i, j, k, l in product(range(m, m + 3), repeat=4):
            if i % 2 or j % 2 or not k % 2 or not l % 2:
                continue
            h = {0, i, j, k + l, k, l, k + j, l + i}
            if h == set(range(m, m + 3)):
                degrees.add((i, j, k, l))
    assert degrees == {(0, 0, k, l) for k in (-1, 1) for l in (-1, 1)}
    print("Equal-span grid levels", sorted(degrees))


def check_signed_orders():
    # Supplementary bounded cross-check of Lemmas 4 and 5.
    # The arguments in the paper cover all exponents.
    def binary(n):
        return n > 0 and any(v >= 0 and (v & (v - 1)) == 0 for v in (n - 1, n + 1))

    def first(n):
        a, j = 2 % n, 1
        while a not in (1, n - 1):
            a, j = 2 * a % n, j + 1
        return j, 1 if a == 1 else -1

    total = 0
    for n in range(1, 129):
        for g in (2**n - 1, 2**n + 1):
            for m in range(1, n + 1):
                for k in (2**m - 1, 2**m + 1):
                    if k == 1 or g % k or binary(g // k):
                        continue
                    assert first(g) == first(g // k)
                    total += 1
    print("Supplementary signed-order checks through exponent 128", total)

    count = 0
    for width in range(1, 8):
        for U in (2**width, -(2**width)):
            for i, j, l in product(range(-5, 6), repeat=3):
                low = min(0, i, j, l)
                n = abs(U**(-low) - U**(i-low) - U**(j-low) + U**(l-low))
                if not n:
                    continue
                o = n // (n & -n)
                if (U - 1) % o == 0:
                    assert binary(o)
                    count += 1
    print("Supplementary sparse divisibility checks", count)


if __name__ == "__main__":
    check_shapes()
    check_levels()
    check_irreducibility()
    check_span_two()
    check_signed_orders()
    print("All minimum assertions passed.")
