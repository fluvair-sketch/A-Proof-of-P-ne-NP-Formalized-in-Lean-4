"""Independent finite check of the two CLASSES OF PANELS in Pinned*.lean.

Variable indices in this script are zero based. A literal is (sign, index).
Only variables present outside the eight-bit prefix are enumerated.
No SAT solver is needed. This script does not evaluate the signature inventory.
"""
from itertools import product
from collections import Counter
import json

from examples import bit, total, back

UNIT = lambda s, i: ((s, i),) * 3
GUARD = (1, 6)
UNITS = (UNIT(1, 0), UNIT(1, 2), UNIT(0, 4))
TAIL = ((1, 0), (0, 0))
EASY = (1, 0, 1, 0, 0, 0, 1, 0)


def encode(form):
    return "".join("".join(str(s) * 2 + "11" * i + "01" for s, i in clause)
                   + "10" for clause in form)


def transduce(form):
    original = encode(form)
    guard = encode([(GUARD,)])[:-2]
    copies = {"01": "11"*8 + "01", "10": "10" + guard}
    return (encode(UNITS) + guard +
            "".join(copies.get(original[j:j+2], original[j:j+2])
                    for j in range(0, len(original), 2)) + encode([TAIL]))


def compile_instance(phi):
    body = tuple((GUARD,) + tuple((s, i + 8) for s, i in c) for c in phi)
    guarded = UNITS + body + ((GUARD,) + TAIL,)
    assert transduce(phi) == encode(guarded)
    fresh = len(encode(guarded)) + 1
    result = []
    for c in guarded:
        if len(c) == 3:
            result.append(c)
        else:
            a, b, d, e = c
            result.extend([(a, b, (1, fresh)), ((0, fresh), d, e)])
            fresh += 1
    base = len(encode(result)) // 2 + 26
    extra = (1 << base.bit_length()) - base
    result.append(TAIL + ((1, extra),))
    assert all(len(c) == 3 for c in result)
    size = len(encode(result))
    radius = 4 * size + 152
    assert size + 38 == 1 << (base.bit_length() + 1)
    assert radius & (radius - 1) == 0
    return result, size, radius


def candidates(alt):
    a = [(1 - bit(t, 2), 0, 1 - bit(t, 1), 0, bit(t, 0) if alt else 0, 0,
          1 if alt else 1 - bit(t, 0), 0) for t in range(8)]
    assert len(set(a)) == 8 and a[0] == EASY
    assert all(p[1::2] == (0, 0, 0, 0) for p in a)
    return a


def evaluate(form, assignment):
    return all(any(assignment.get(i, 0) == s for s, i in c) for c in form)


def live(form, word):
    assignment = dict(enumerate(word))
    # The final clause is a tautology. Assigning its last variable zero
    # when it occurs nowhere else preserves both positive and negative cases.
    free = sorted({i for c in form for _, i in c if i >= len(word)})
    for values in product((0, 1), repeat=len(free)):
        assignment.update(zip(free, values))
        if evaluate(form, assignment):
            return True
    return False


def verify(phi, report=False):
    sat = live(phi, ())
    out, size, radius = compile_instance(phi)
    assert evaluate(out, dict(enumerate(EASY)))
    records = {}
    for alt in (False, True):
        words = candidates(alt)
        labels = [live(out, w) for w in words]
        masks = [sum(int(labels[i ^ j]) << j for j in range(8)) for i in range(8)]
        square_pattern = masks == [1 << i for i in range(8)]
        assert square_pattern == (alt or not sat)
        assert total(masks) == int(alt or not sat)
        if report:
            records["backup" if alt else "pinned"] = {
                "slot_000_001": "".join(map(str, words[1])),
                "live_corners": [format(i, '03b') for i, l in enumerate(labels) if l],
                "rows": masks, "total": total(masks),
                "fixed_masks": sum(back(masks, m) == m for m in range(256))}
    if report:
        return {"source_sat": sat, "formula_bits": size, "public_row_bits": radius-2,
                "radius_base": radius, "solution": "".join(map(str, EASY)), **records}
    return sat


def main():
    clauses = list(product(product((0, 1), range(2)), repeat=3))
    counts = Counter()
    for n in (0, 1, 2):
        for src in product(clauses, repeat=n):
            counts[verify(src)] += 1
    sat = verify((UNIT(1, 0), UNIT(1, 0)), True)
    unsat = verify((UNIT(1, 0), UNIT(0, 0)), True)
    assert sum(counts.values()) == 4161 and counts[False] == 4
    assert sat["formula_bits"] == unsat["formula_bits"]
    assert sat["pinned"]["fixed_masks"] == 16
    print(json.dumps({"sources": sum(counts.values()), "satisfiable": counts[True],
        "unsatisfiable": counts[False], "sat_example": sat, "unsat_example": unsat}, indent=2))


if __name__ == "__main__":
    main()
