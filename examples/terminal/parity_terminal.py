"""Independent small checks of final windows and the four forward addresses."""
from itertools import product
from pathlib import Path
import json


def chronological(n):
    # Candidate k passes every core row except k.
    out = []
    for t in range(1, n-1):
        past = list(range(t))
        tests = []
        for x, y in product((0, 1), repeat=2):
            rows = past + [t if x else 0, t+1 if y else 0]
            can = any(k not in rows for k in range(n))
            tests.append(int(not can))
        assert tests == [0, 0, 0, int(t+2 == n)]
        out.append({"past": t, "refusal": "".join(map(str, tests))})
    return out


def targets():
    # Fixed mask makes the mask part of the affine term a constant.
    addrs = [(0, 1), (0, 3), (1, 0), (1, 2)]
    assert all(x != y and x != 3 for x, y in addrs)
    patterns = {}
    for coefficients in range(32):
        result = []
        for x, y in addrs:
            reverse = (1 << 4) | (y << 2) | x
            low = (reverse & coefficients).bit_count() % 2
            result.append(int(y == 3) ^ low)
        assert sum(result) % 2 == 1
        assert (result[0] != result[1]) ^ (result[2] != result[3])
        text = "".join(map(str, result))
        patterns[text] = patterns.get(text, 0) + 1
    return {"forward_pairs": [[format(x, "02b"),format(y, "02b")] for x,y in addrs],
            "target_counts_for_affine_terms": patterns}


for length in range(3, 65):
    chronological(length)
data = {"lengths_checked": [3,64], "example_length_8": chronological(8), **targets()}
text = json.dumps(data, indent=2)
Path(__file__).with_suffix(".json").write_text(text+"\n",encoding="utf-8")
print(text)
