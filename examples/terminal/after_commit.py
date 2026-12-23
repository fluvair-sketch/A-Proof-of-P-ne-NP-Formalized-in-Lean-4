"""Small set systems modelling the quantifier order, independent of Lean."""
from itertools import combinations
from pathlib import Path
import json


def covers(x, subset):
    return (x & subset) == subset


def rows(x):
    return [b for b in (1, 2, 4, 8) if x & b]


def maximal(x, states):
    return all(y == x or not covers(y, x) for y in states)


def run():
    total = moves = cases = extra = conflicts = 0
    for family in range(1, 1 << 16):
        states = [i for i in range(16) if family & (1 << i)]
        tops = [i for i in states if maximal(i, states)]
        total += 1
        for c in tops:
            for d in states:
                if covers(c, d):
                    continue
                moves += 1
                for r in rows(d & ~c):
                    cases += 1
                    possible = [e for e in tops if e & r and covers(e, c & d)]
                    best = [e for e in possible if
                            all((c & u) == (c & e) or not covers(u, c & e) for u in possible)]
                    assert best
                    if not any(c & e == c & d for e in best):
                        extra += 1
                    for e in best:
                        losses = c & ~e
                        assert losses and not (losses & d)
                        for j in rows(losses):
                            conflicts += 1
                            assert not any(covers(v, (c & e) | r | j) for v in states)
                            assert e & r and not e & j and c & j and not c & r
    return dict(families=total, changes=moves, chosen_gains=cases,
                requiring_restoration=extra, pinned_losses=conflicts)


def six():
    # 1,2 are the old checks A,B. 4,8 are the gains R,S.
    codes = [sum(pair) for pair in combinations((1, 2, 4, 8), 2)]
    assert all(maximal(c, codes) for c in codes)
    assert all(any(covers(v, r|j) for v in codes) for r in (4, 8) for j in (1, 2))
    assert not any(covers(v, 4|8|1) for v in codes)
    assert not any(covers(v, 1|4|2) for v in codes)
    return {"all_maximal": True, "old": "AB", "submitted": "RS",
            "gain_kept": "R", "improved": "AR", "forced_loss": "B",
            "can_keep_R_and_B": True, "can_keep_A_R_B": False}


def slots(n):
    half = n//2
    pairs = []
    for i in range(1, n):
        k = next(k for k in range(1, n) if i != k and (i < half) == (k < half))
        mask = (1 << i) | (1 << k)
        assert mask & 1 == 0
        assert (mask & ((1 << half)-1)).bit_count() % 2 == 0
        assert not (mask >> half) or not (mask & ((1 << half)-1))
        assert ((mask >> i) ^ mask) & 1
        pairs.append([i+1,k+1])
    return {"width":n, "slot_and_companion":pairs}


result = {"exhaustive":run(), "example":six(), "physical_slots":[slots(8),slots(16)]}
Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n",encoding="utf-8")
print(result)
