"""Small checks independent of the Lean proof, run with python -B.
The signature theorem, oracle construction and asymptotic lower bounds
are mathematical results. No such claim is inferred from this script.
"""
from collections import Counter
from itertools import product
import json
from examples import F, code, conv, back, total
from pinned_examples import UNIT, GUARD, TAIL, UNITS, candidates, encode, evaluate, live


def flip(mask):
    return ((mask & 0x55) << 1) | ((mask & 0xaa) >> 1)


def compress(s):
    # Trit codes for 00, 10, 01, 11 with the first bit on the LSB side.
    return tuple((0, 1, 0, 2)[(s >> (2*j)) & 3] for j in range(4))


def recover(merged, trits):
    return sum(((2, 1, 3)[t] if merged & (1 << (2*j)) else 0) << (2*j)
               for j, t in enumerate(trits))


def all_masks():
    counts = 0
    for anchor in range(256):
        if anchor.bit_count() % 2 == 0:
            continue
        assert flip(anchor) != anchor
        conv_table = tuple(conv(anchor, mask) for mask in range(256))
        def turn(r):
            return conv_table[flip(conv_table[r])]
        def merged(r):
            m = conv_table[r]
            return conv_table[m | flip(m)]
        hist = Counter()
        notes = set()
        for r in range(256):
            assert turn(r) == flip(r) and turn(turn(r)) == r
            assert conv_table[conv_table[r]] == r
            out = merged(r)
            assert merged(out) == out and merged(flip(r)) == out
            assert (out == r) == (flip(r) == r)
            note = compress(conv_table[r])
            assert conv_table[recover(conv_table[out], note)] == r
            notes.add((out, note))
            hist[out] += 1
            counts += 1
        assert len(notes) == 256 and len(hist) == 16 and hist[255] == 81
        assert Counter(hist.values()) == {1:1, 3:4, 9:6, 27:4, 81:1}
    return {"odd_anchors": 128, "checked_pairs": counts, "image_size": len(hist),
            "fibers_by_size": dict(sorted(Counter(hist.values()).items())),
            "max_fiber": max(hist.values()), "side_bits": (max(hist.values())-1).bit_length()}


def build(phi, m):
    # The StaticGate formula. The source here is an exact 3-CNF.
    guarded = UNITS + tuple((GUARD,) + tuple((s, i+8) for s,i in c) for c in phi)
    guarded += ((GUARD,) + TAIL,)
    fresh = len(encode(guarded)) + 1
    out = []
    for c in guarded:
        if len(c) == 3:
            out.append(c)
        else:
            a,b,d,e = c
            out.extend([(a,b,(1,fresh)),((0,fresh),d,e)])
            fresh += 1
    index = len(encode(out))//2 + 26 + 2*m
    pad = (1 << (index.bit_length()+1))-index
    out.append(TAIL+((1,pad),))
    length = len(encode(out))
    radius = 4*(length+38+4*m)
    assert radius & (radius-1) == 0
    return out, length, radius


def real_case():
    m = 2
    phi = (((0,0),(0,1),(0,1)),)  # not x0 OR not x1
    out, length, radius = build(phi,m)
    cases = {}
    collected = {}
    for a in product((0,1),repeat=m):
        key = ''.join(map(str,a))
        possible = live(phi,a)
        named, alternate = [], []
        for alt, rows in [(False,named),(True,alternate)]:
            word = [p+a for p in candidates(alt)]
            assert evaluate(out,dict(enumerate(word[0])))
            pattern = [live(out,p) for p in word]
            for i in range(8):
                rows.append(sum(int(pattern[i^j]) << j for j in range(8)))
            assert total(rows) == int(alt or not possible)
            if not alt:
                straight = [sum(int(pattern[i^j] and word[i^j][6]) << j for j in range(8)) for i in range(8)]
                cross = [sum(int(pattern[i^j] and not word[i^j][6]) << j for j in range(8)) for i in range(8)]
                assert all((p | q) == r for p,q,r in zip(straight,cross,rows))
                for r in range(256):
                    assert back(straight,r) == r
                    assert back(cross,r) == (flip(r) if possible else 0)
                    assert flip(back(cross,r)) == (r if possible else 0)
                    assert back(rows,back(rows,r)) == back(rows,r)
                stem = word[1]
                witnesses = []
                free = sorted({k for c in out[:-1] for _,k in c if k >= len(stem)})
                for vals in product((0,1),repeat=len(free)):
                    alpha = dict(enumerate(stem))
                    alpha.update(zip(free,vals))
                    if evaluate(out,alpha):
                        w = tuple(alpha.get(j,0) for j in range(max(alpha)+1))
                        assert w[8:8+m] == a and len(w) <= length+1
                        assert collected.setdefault(w,a) == a
                        witnesses.append(w)
                assert bool(witnesses) == possible
        cases[key] = {"counterexample": possible, "isolated": not possible,
                      "named_K": total(named), "alternative_K": total(alternate),
                      "straight": back(straight,F), "cross": back(cross,F),
                      "straightened": flip(back(cross,F)), "merged": back(named,F),
                      "merged_twice": back(named,back(named,F))}
    assert [k for k,v in cases.items() if v["isolated"]] == ["11"]
    return {"formula_bits":length, "wire_bits":radius-2, "radius_base":radius, "m":m,
            "anchor_hex":f"{F:02X}", "anchor_code":f"{code(F):03X}",
            "turned_hex":f"{flip(F):02X}", "turned_code":f"{code(flip(F)):03X}",
            "addresses":cases}


def matching():
    examples = 0
    for n in range(7):
        N = 1 << n
        for b,z in product((0,1),range(N)):
            edges = [(a,(a,z)) for a in range(N) if a != z or b == 0]
            assert len(set(u for u,_ in edges)) == len(set(v for _,v in edges)) == N-b
            assert set(range(N)).difference(u for u,_ in edges) == ({z} if b else set())
            assert bool(any(a==u==v for a,(u,v) in edges)) == (not b)
            for prime in (3,5,19):
                midpoint = (len(edges)*pow(2,-3*n,prime)) % prime
                assert int((midpoint*pow(2,3*n,prime)) % prime != N % prime) == b
            examples += 1
    return {"slices":examples,"n_range":[0,6],"prime_fields":[3,5,19]}


if __name__ == "__main__":
    print(json.dumps({"cut":all_masks(), "explicit":real_case(), "matching":matching()}, indent=2))
