"""Small 3-CNF for the one-product example. Independent of the Lean compiler."""
import json
from itertools import product
from pathlib import Path

# Variable order x1 x2 y1 y2 a b | l h t
# a is a mask, b the branch, l = x1*x2, h = y1*y2, t = a*h.
def define_and(p, q, out):
    return [(-p, -q, out), (p, -out, -out), (q, -out, -out)]


clauses = (define_and(1, 2, 7) + define_and(3, 4, 8) +
           define_and(5, 8, 9) + [(6, 7, 9), (6, -7, -9)])


def holds(word):
    return all(any(word[abs(v)-1] == int(v > 0) for v in clause) for clause in clauses)


def show(word):
    return ''.join(map(str, word))


solutions = [w for w in product((0,1), repeat=9) if holds(w)]
rows = []
for key in product((0,1), repeat=5):
    x1, x2, y1, y2, mask = key
    old = x1 & x2
    target = old ^ (mask & y1 & y2)
    options = [w for w in solutions if w[:5] == key]
    backup, = [w for w in options if w[5] == 1]
    parent = min(options)
    live = any(w[5] == 0 for w in options)
    assert int(live) == target == int(backup != parent)
    assert holds(backup) and holds(parent)
    rows.append(dict(x=show(key[:2]), y=show(key[2:4]), mask=mask,
                     original_reject=old, target=target, reverse_reject=int(not live),
                     backup=show(backup), selected=show(parent)))
display = [next(d for d in rows if (d["x"], d["y"], d["mask"]) == (x,y,1))
           for x,y in (("00","01"), ("00","11"), ("01","00"), ("01","10"))]
assert [d['target'] for d in display] == [0,1,0,0]
assert not any(d['original_reject'] for d in display)
report = dict(variables="x1 x2 y1 y2 a b l h t", clauses=clauses,
              assignments=512, solutions=len(solutions), addresses=len(rows), forward=display,
              all=rows)
path = Path(__file__).with_suffix(".json")
path.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:report[k] for k in ('assignments','solutions','addresses','forward')}))
