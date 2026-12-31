"""Independent exact checks of the four-target identities, diagram coverage and residues."""
from collections import Counter
from itertools import product, permutations
from pathlib import Path
from re import findall


def plus(*terms):
    z = Counter()
    for T in terms:
        z.update(T)
    return {k: v for k, v in z.items() if v}


def shifted(P, j=0, s=1):
    return {i+j: v*s for i, v in P.items()}


def times(P, Q):
    return plus(*(shifted(P, j, s) for j, s in Q.items()))


def square(P):
    return times(P, P)


e = {0: 1}
A = {0: 1, 2: -1}
B = times(A, {0: 1, 4: 1})
C = plus(B, shifted(A, 2, -1))
R = {0: 2, 2: 3, 4: 2}
T = times(R, plus(shifted(square(C), 0, 4), {6: -1}))
# X has degree 1. The original parameter Y is X^2.
assert C == {0: 1, 2: -2, 4: 2, 6: -1}
assert T == dict(zip(range(0, 17, 2), (8, -20, 24, -18, 5, -18, 24, -20, 8)))
F = plus(e, shifted(C, -3, -2))
J = plus(F, shifted(F, 3, -2))
I = plus(J, shifted(F, -2, -2))
K = plus(I, shifted(I, -3, 2))
assert shifted(plus(K, shifted(J, 2, -2)), 8) == T
J0 = plus(e, shifted(C, 0, 4))
J1 = plus(shifted(C, -4, -2), {2: -2})
I0 = plus(J0, {-2: -2})
I1 = plus(J1, shifted(C, -6, 4))
K0 = plus(I0, shifted(I1, -2, 2))
assert shifted(plus(K0, shifted(J0, 2, -2)), 8) == T
assert all(all(i % 2 == 0 for i in H) for H in (J0, J1, I0, I1, K0, T))
for P, Q, Z in ((J0, J1, J), (I0, I1, I)):
    assert plus(P, shifted(Q, 1)) == Z
masses = [sum(map(abs, H.values())) for H in (A, B, C, T)]
assert masses == [2, 4, 6, 145]
assert 32 * max(masses[:3]) + masses[3] < 2**9
assert 7 * 48 * 8 == 2688


def specialize(P, y):
    return sum(v * pow(y, j // 2) for j, v in P.items())


def finite(k):
    M = (2**61 + 1) // 3
    G = {pow(2, j, M) for j in range(122)}
    assert len(G) == 122 and M - 1 in G
    for q in range(1, 49):
        images = {pow(2, k % 2 + 2*q*j, M) for j in range(61)}
        assert len(images) == 61 and pow(2, k, M) in images
    raw = [specialize(H, 2**k) % M for H in (e, A, B, C, T)]
    L = {0} | {u*v % M for u in G for v in raw[:-1]}
    S = {(x + y) % M for x in L for y in L}
    assert all(x == 0 or x * pow(x, -1, M) % M == 1 for x in S)
    print("k", k, "labels and target", raw, "singles", len(L), "pairs", len(S))
    return S


# Independent ordered diagrams and a direct check of the changes of units.
# Every directed path is tested in the free abelian group on all parent
# slots.  The selected normalization edges agree with the table generator.
def ordered(n):
    seen = set()
    count = 0
    for w in product(*(range(j) for j in range(1, n+1) for _ in range(2))):
        if set(w) != set(range(n)):
            continue
        count += 1
        pairs = [tuple(sorted(w[j:j+2])) for j in range(0,2*n,2)]
        t = sum(pairs, ())
        if t in seen:
            continue
        seen.add(t)
        dim = len(t)
        units = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]

        def signed_sum(a,b,s=1):
            return tuple(x + s*y for x,y in zip(a,b))

        # The consumer encountered first in the reverse gate order
        # chooses the scale of a previously unvisited source gate.
        scale = {n: (0,) * dim}
        edges, shifts = {}, {}
        for g in range(n,0,-1):
            for j in (2*g-2,2*g-1):
                v = signed_sum(scale[g], units[j])
                if t[j] == 0:
                    shifts[j] = v
                elif t[j] not in scale:
                    scale[t[j]] = v
                else:
                    edges[j] = signed_sum(v,scale[t[j]],-1)
        masks = {j:1<<i for i,j in enumerate(edges)}
        rows = {j:[] for j in shifts}

        def walk(g, path, mask):
            for j in (2*g-2, 2*g-1):
                h = signed_sum(path,units[j])
                if t[j]:
                    walk(t[j],h,mask|masks.get(j,0))
                else:
                    v = shifts[j]
                    for i,edge in edges.items():
                        if mask & masks[i]:
                            v = signed_sum(v,edge)
                    assert v == h
                    rows[j].append(mask)
        walk(n,(0,)*dim,0)
        L = list(rows.values())
        assert len(L) + len(edges) == n + 1
        assert all(len(set(X)) == len(X) for X in L)
        yield L
    print("ordered useful diagrams",n,count)
def canonical(X, k):
    ans = []
    for perm in permutations(range(k)):
        C = [[sum(((i >> p) & 1) << j for j,p in enumerate(perm)) for i in L]
             for L in X]
        for t in range(1 << k):
            r = []
            for A0 in C:
                A = [i ^ t for i in A0]
                common = (1 << k) - 1
                for a in A:
                    common &= a
                r.append(sum(1 << (i ^ common) for i in A))
            ans.append(tuple(sorted(r)))
    return min(ans)


def verify_header():
    header = Path(__file__).with_name("mask_data.hpp").read_text(encoding="utf-8-sig")
    tags = {4: set(), 5: set()}
    for line in header.splitlines():
        if not line.startswith(" {"):
            continue
        n, row, p, k, _, count, *masks = map(int, findall(r"\d+", line))
        assert len(masks) == p and masks[0] == masks[1]
        assert k == n + 1 - p
        vals = [[j for j in range(1 << k) if x & (1 << j)] for x in masks]
        tags[n].add(canonical(vals, k))

    for n in (4, 5):
        by_ports = Counter()
        covered = set()
        for L in ordered(n):
            p = len(L)
            by_ports[p] += 1
            tag = canonical(L, n + 1 - p)
            covered.add(tag)
        print("useful diagrams", n, sorted(by_ports.items()),
              "normalized formulas", len(covered))
        assert covered == tags[n]
        assert len(tags[n]) == (14 if n == 4 else 51)


if __name__ == "__main__":
    print("Masses", masses)
    for r in range(4, 9):
        a,b,c,t = [specialize(H, 2**r) for H in (A, B, C, T)]
        assert t % 8 == 0 and 1 < -a < -c < -b < t // 8
        assert all(x % 2 for x in (a, b, c, t // 8))
    for k in (7,8):
        finite(k)
    verify_header()
    print("All assertions passed.")
