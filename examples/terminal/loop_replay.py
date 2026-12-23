"""Small finite checks. The prefix order is left to right in printed words."""
from itertools import combinations
import json
from pathlib import Path


def trial(n):
    h = n//2
    low = (1 << h) - 1
    even = [x for x in range(1 << n) if not x.bit_count()%2]
    def parity(x, k):
        return (x & ((1 << k)-1)).bit_count()%2
    def form(x):
        return format(x, f"0{n}b")[::-1]
    data = []
    for k in range(2, n):
        if k == h:
            continue
        i, j = k-1, k
        x = (1 << i) | (1 << j)
        assert (i<h) == (j<h)
        assert parity(x,1)==parity(x,h)==0
        assert [b for b in range(n+1) if parity(x,b)] == [k]
        assert ((x >> i) ^ x) & 1 == 1
        data.append([k, form(x)])
    keys = [set(), set()]
    for x in even:
        a, b = x & low, x >> h
        tag = (a ^ b) & (low >> 1)
        last = tag.bit_count()%2
        assert a ^ b == tag | (last << (h-1))
        for s,side in enumerate((a,b)):
            keys[s].add((side,tag))
    assert [len(k) for k in keys] == [len(even)]*2
    return {"n":n, "even":len(even), "tag_bits":h-1, "paired_decoded":[len(k) for k in keys],
            "isolated_changes":data}


def three_rows():
    histogram = {}
    for menu in range(1,256):
        codes = [c for c in range(8) if menu & 1<<c]
        feasible = [d for d in range(8) if any(c & d == d for c in codes)]
        tops = [d for d in feasible if not any(d!=e and d & e == d for e in feasible)]
        # Incompatibility is tested against all choices, including nonmaximal ones.
        ok = lambda req: all((d|e) not in feasible for d,e in combinations(req,2))
        assert ok(tops)
        assert not any(ok(req) for req in combinations(feasible,len(tops)+1))
        histogram[len(tops)] = histogram.get(len(tops), 0)+1
    return histogram


result = {"halves":[trial(8),trial(16)], "peak_histogram":three_rows()}
data = json.dumps(result, indent=2)
Path(__file__).with_suffix(".json").write_text(data+"\n", encoding="utf-8")
print(data)
