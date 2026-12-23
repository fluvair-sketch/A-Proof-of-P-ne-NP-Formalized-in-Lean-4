"""Finite numerical checks for the report. Run with ordinary Python 3.

No imported Lean objects or cryptographic assumptions are used. This
checks example values, not the quantified asymptotic or machine results.
"""
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
import json
import re


def kernel_columns():
    path = Path(__file__).resolve().parents[2] / "lean" / "src" / "Weave" / "KernelConstants.lean"
    source = path.read_text(encoding="utf-8").split("def kappa", 1)[1].split("\n\n", 1)[0]
    entries = re.findall(r"\| \((true|false),\s+(true|false),\s+(true|false)\)\s*=> (\d+)", source)
    data = {4 * (i == "true") + 2 * (j == "true") + (k == "true"): int(v)
            for i, j, k, v in entries}
    assert set(data) == set(range(8))
    return tuple(data[i] for i in range(8))


K = kernel_columns()
F = (1 << 1) | (1 << 3) | (1 << 4)


def bit(g, j):
    return (g >> j) & 1


def code(mask):
    return reduce(xor, (K[j] for j in range(8) if bit(mask, j)), 0)


def conv(f, g):
    return sum((sum(bit(f, i) * bit(g, i ^ j) for i in range(8)) & 1) << j
               for j in range(8))


def read13b(t):
    return sum(bit(t, j) for j in (0, 1, 3, 4, 5, 8)) & 1


def total(rows):
    return reduce(xor, (code(conv(F, r)) for r in rows), 0)


def project(rows, g):
    return sum(bool(r & g) << j for j, r in enumerate(rows))


def back(rows, g):
    return conv(F, project(rows, conv(F, g)))


def real_instance():
    # Position of the encoded variables is zero based; a sign bit
    # is followed by as many ones as the variable index.
    def double(raw):
        return "".join(b * 2 for b in raw)

    def delimiter(raw):
        return double(raw) + "01"

    formula = "".join(delimiter("1" + "1" * j) * 3 + "10" for j in (0, 2, 6))
    words = [f"{1-bit(v,2)}0{1-bit(v,1)}000{1-bit(v,0)}0" for v in range(8)]
    rows = [[words[i ^ j] for j in range(8)] for i in range(8)]
    packed = delimiter(formula)
    wires = [delimiter(packed) + "".join(map(delimiter, row)) for row in rows]
    labels = [sum(all(w[j] == "1" for j in (0, 2, 6)) << i
                  for i, w in enumerate(row)) for row in rows]
    assert len(formula) == 90 and set(map(len, wires)) == {510}
    assert labels == [1 << i for i in range(8)]
    assert words[0] == "10100010"
    return dict(formula_bits=len(formula), board_bits=len(wires[0]),
                candidates=words, unique_word=words[0], row_masks=labels)


def field_test():
    # Both polynomials agree on every Boolean vertex. At 1/2 they differ.
    p, n = 19, 5
    def canonical(z):
        value = 1
        for b in z:
            value = value * (1 - b) % p
        return value
    def altered(z):
        return (1 - 2 * z[0]) * canonical(z) % p
    vertices = list(product((0, 1), repeat=n))
    assert all(canonical(z) == altered(z) == int(not any(z)) for z in vertices)
    middle = [pow(2, -1, p)] * n
    assert (pow(2, n, p) * canonical(middle)) % p == 1
    assert altered(middle) == 0
    return dict(field=p, dimension=n, checked_vertices=len(vertices),
                midpoint=middle[0], multilinear=canonical(middle), multiquadratic=altered(middle))


def main():
    assert code(F) == 0x6EB
    assert len({code(x) for x in range(256)}) == 256
    for a, b, c in product((0, 1), repeat=3):
        place = 4 * a + 2 * b + (b ^ c)
        assert read13b(code(conv(F, 1 << place))) == (a + b + c == 1)
    real = real_instance()
    rows = real["row_masks"]
    shifted = [rows[i] for i in (0, 1, 5, 3, 4, 2, 6, 7)]
    copied = [rows[1]] + rows[1:]
    assert total(rows) == total(shifted) == 1 and total(copied) != 1
    assert {total([g] * 8) for g in range(256)} == {0}
    assert all(back(rows, g) == g for g in range(256))
    assert all(back(shifted, back(shifted, g)) == g for g in range(256))
    changed = [g for g in range(256) if back(shifted, g) != g]
    assert len(changed) == 128 and F not in changed and 1 not in changed
    costs = []
    for m, n in ((0, 0), (3, 6), (8, 8), (16, 16)):
        costs.append(dict(m=m, n=n, full=2 ** (m + n + 6),
                          sparse=(2 ** m + 7) * 8 * 2 ** n,
                          log2_density_upper=m + 24 - 8 * 2 ** n))
    print(json.dumps(dict(real=real, anchor=f"0x{code(F):03x}",
                          diagonal=[f"0x{code(conv(F,r)):03x}" for r in rows],
                          totals=dict(identity=total(rows), transposed=total(shifted),
                                      duplicated=f"0x{total(copied):03x}"),
                          changed_after_swap=len(changed), first_changed=changed[0],
                          first_returned=back(shifted,changed[0]),
                          field=field_test(), costs=costs), indent=2))


if __name__ == "__main__":
    main()
