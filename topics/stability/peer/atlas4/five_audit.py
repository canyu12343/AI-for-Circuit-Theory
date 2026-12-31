"""Independent list-of-coefficients check of five_field.cpp.

Run this script after compiling five_audit.cpp into five_audit.exe.
"""

from pathlib import Path
import subprocess

from five_patterns import table

p = 53


def normalize(F):
    return tuple((x - F[-1]) % 3 for x in F)


def decode(a, b):
    assert a >= 0 and b >= 0 and a & b == 0
    assert (a | b) < 2**52
    return tuple((((a >> i) & 1) - ((b >> i) & 1)) % 3 for i in range(p))


def plus(*terms):
    return normalize([sum(X) for X in zip(*terms)])


def times(A, B):
    F = [0] * p
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                F[(i+j) % p] += a * b
    return normalize(F)


one = (1,) + (0,) * 52
zero = (0,) * 53


def evaluate(X, abc):
    terms = []
    for row in X:
        term = one
        for n, y in zip(row, abc):
            if n == 1:
                term = times(term, y)
            elif n == -1:
                # Inversion of a signed power of x.
                term = times(term, normalize([y[0], *y[:0:-1]]))
            else:
                assert n == 0
        terms.append(term)
    return plus(*terms)


def run():
    exe = Path(__file__).resolve().with_name("five_audit.exe")
    lines = subprocess.check_output([str(exe)], text=True, encoding="utf-8").splitlines()
    arithmetic = formulas = 0
    for line in lines:
        row = line.split()
        if row[0] not in ("arithmetic", "formula"):
            continue
        j = 1 if row[0] == "arithmetic" else 2
        cols = [decode(int(x), int(y)) for x, y in zip(row[j::2], row[j+1::2])]
        if row[0] == "arithmetic":
            a, b, c, R, M, I, W = cols
            assert plus(a, b) == R
            assert times(a, b) == M
            assert times(a, I) == one
            assert plus(M, c) == W
            arithmetic += 1
        else:
            a, b, c, C, D, E = cols
            H = table[int(row[1]) - 1]
            expected = [evaluate(X, (a, b, c)) for X in H]
            assert expected + ([zero] if len(H) == 3 else []) == [C, C, D, E]
            formulas += 1
    assert (arithmetic, formulas) == (100, 39)
    assert lines[-1] == "Positive tests passed."
    print("Independent arithmetic checks", arithmetic)
    print("Formula checks against the mask table", formulas)
    print("Positive tests and all assertions passed.")


if __name__ == "__main__":
    run()
