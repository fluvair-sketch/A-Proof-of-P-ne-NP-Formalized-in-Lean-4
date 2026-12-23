"""Finite checks of the projection example and the extra-row criterion."""
from itertools import combinations
import json
from pathlib import Path


def projections():
    even = [x for x in range(256) if x.bit_count() % 2 == 0]
    def test(side, probe):
        seen = {}
        for x in even:
            key = (x & side, x & 1 if probe else None)
            seen.setdefault(key, set()).add((x & 1, (x & 15).bit_count() % 2))
        return sum(len(answers) > 1 for answers in seen.values())
    values = [[test(side, probe) for side in (15, 240)] for probe in (False, True)]
    assert values == [[0, 16], [0, 0]]
    return {"even_masks": len(even), "ambiguous_before": values[0],
            "ambiguous_after": values[1]}


def outside():
    # Each pattern lists the extra rows passed by a single history-preserving code.
    # Examine every nonempty family of such patterns, with repetitions dropped.
    counts = {"common": 0, "fork_immediate": 0, "fork_after_shared_row": 0}
    for family in range(1, 1 << 8):
        codes = [c for c in range(8) if family & (1 << c)]
        def can(d):
            return any(c & d == d for c in codes)
        union = 0
        for c in codes:
            union |= c
        common = can(union)
        forks = [(d, i, j) for d in range(8) for i,j in combinations((1, 2, 4), 2)
                 if not (d & (i|j)) and can(d|i) and can(d|j) and not can(d|i|j)]
        assert bool(forks) == (not common)
        for c in codes:
            if any(c != z and c & z == c for z in codes):
                continue
            assert (c != union) == bool(forks)
            for r in (1, 2, 4):
                if union & r and not c & r:
                    assert any((d | i) & c == d | i and j == r
                               for d,x,y in forks for i,j in ((x,y),(y,x)))
        if common:
            counts["common"] += 1
        elif any(d == 0 for d,_,_ in forks):
            counts["fork_immediate"] += 1
        else:
            counts["fork_after_shared_row"] += 1
    assert sum(counts.values()) == 255
    return counts


if __name__ == "__main__":
    result = {"projection": projections(), "three_extra_rows": outside()}
    text = json.dumps(result, indent=2)
    Path(__file__).with_suffix(".json").write_text(text + "\n", encoding="utf-8")
    print(text)
