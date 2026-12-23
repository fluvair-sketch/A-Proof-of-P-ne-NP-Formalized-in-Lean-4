"""Two small real inputs with both empty and occupied address classes.
This is a hand-sized instance of the truth rule, not a serialization
of the full uniform Cook--Levin simulation in TwoShores.lean.
"""
import json
from itertools import product
from pathlib import Path
from examples import total
from pinned_examples import candidates, encode, evaluate
from cut_examples import build

outdir = Path(__file__).parent / "examples"
outdir.mkdir(exist_ok=True)


def sat_assignment(form, prefix):
    used = sorted({i for c in form for _, i in c if i >= len(prefix)})
    for bits in product((0,1),repeat=len(used)):
        values = dict(enumerate(prefix))
        values.update(zip(used,bits))
        if evaluate(form,values):
            result = ''.join(str(values.get(j,0)) for j in range(max(values)+1))
            assert evaluate(form,dict(enumerate(map(int,result))))
            return result
    return None


def recover(raw):
    form, clause, lit = [], [], []
    for i in range(0,len(raw),2):
        pair = raw[i:i+2]
        if pair in {"00","11"}:
            lit.append(int(pair[0]))
        elif pair == "01":
            assert lit and all(lit[1:])
            clause.append((lit[0],len(lit)-1))
            lit = []
        else:
            assert pair == "10" and not lit and len(clause) == 3
            form.append(tuple(clause))
            clause = []
    assert not clause and not lit
    return form


def case(sign):
    # Address (c,w), free bit t. For c=0 test whether there exists t
    # satisfying t AND literal(t). For c=1 test whether w fails.
    source = (((1,0),(1,2),(1,2)),
              ((1,0),(sign,2),(sign,2)),
              ((0,0),(0,1),(1-sign,1)))
    form, length, radius = build(source,2)
    stem = "mixed-sat" if sign else "mixed-unsat"
    raw = encode(form)
    assert recover(raw) == form
    dimacs = ["c K15 cut, 1-based DIMACS numbers, project indices start at 0",
              f"p cnf {1 + max(i for clause in form for _,i in clause)} {len(form)}"]
    for clause in form:
        dimacs.append(" ".join(str(i+1 if s else -i-1) for s,i in clause)+" 0")
    (outdir/(stem+".cnf")).write_text("\n".join(dimacs)+"\n",encoding="ascii")
    (outdir/(stem+".bits")).write_text(raw,encoding="ascii")
    # Canonical pair of the formula and the unary address length 11.
    query="".join(b*2 for b in raw)+"01"+"11"
    (outdir/(stem+".query")).write_text(query,encoding="ascii")
    records = {}
    for a in product((0,1),repeat=2):
        address = ''.join(map(str,a))
        expected = bool(sign if not a[0] else not (sign and a[1]))
        alive = sat_assignment(source,a) is not None
        assert expected == alive
        named = []
        for alt in (False, True):
            words = [p+a for p in candidates(alt)]
            checks = [sat_assignment(form,w) for w in words]
            flags = [w is not None for w in checks]
            assert flags == [True, False if alt else alive]+[False]*6
            rows = [sum(int(flags[i^j]) << j for j in range(8)) for i in range(8)]
            assert total(rows) == (1 if alt or not alive else 0)
            if not alt:
                named = checks
        if named[1] is not None:
            assert named[1][8:10] == address
        records[address] = dict(isolated=not alive, named_total=int(not alive),
            backup_total=1, diagonal="10100010"+address, flip_prefix="10100000"+address,
            one_flip_witness=named[1])
    holes = [a for a,r in records.items() if r["isolated"]]
    assert holes and len(holes)<4 and all(int(a[0])==sign for a in holes)
    details = dict(source_sat=bool(sign), variable_order="c,w,t", formula_bits=length,
        public_row_bits=radius-2, unary_length=2, unique_side=sign, holes=holes, records=records)
    (outdir/(stem+".json")).write_text(json.dumps(details,indent=2)+"\n",encoding="utf8")
    return dict(source_sat=bool(sign), formula_bits=length, query_bits=len(query), radius=radius,
                holes=holes, common_side=sign, clauses=len(form))


if __name__ == "__main__":
    print(json.dumps([case(1),case(0)],indent=2))
