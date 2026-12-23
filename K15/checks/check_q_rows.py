"""Direct finite audit of the 21-variable, 201-clause Q board.

The 14 public choices are the six target bits and the two four-bit pin
fields. The two format positions are fixed at zero. One integer bit per
assignment checks the original DIMACS clauses, independently of the
six-equation interpretation.
"""
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_qbase import errors, residual

def bit_plane(index):
    period = 1 << (18-index)
    plane = ((1 << period)-1) << period
    for p in range(19-index, 19):
        plane |= plane << (1 << p)
    return plane

def models():
    lines = (HERE / 'q-relation.cnf').read_text(encoding='ascii').splitlines()
    assert lines[0] == 'p cnf 21 201' and len(lines) == 202
    variables = [bit_plane(i) for i in range(19)]
    variables[6:6] = [0, 0]
    limit = (1 << (1 << 19))-1
    accepted = limit
    for line in lines[1:]:
        a, b, c, end = map(int, line.split())
        assert end == 0
        clause = 0
        for v in (a, b, c):
            assert 1 <= abs(v) <= 21
            value = variables[abs(v)-1]
            clause |= value if v > 0 else limit ^ value
        accepted &= clause
    return accepted.to_bytes(1 << 16, 'little')

def main():
    packed = models()
    answers = [f'{n:04b}' for n in range(16)]
    live = blocked = 0
    for row in range(1 << 14):
        fields = f'{row:014b}'
        c, mask, val = fields[:6], fields[6:10], fields[10:]
        theta = str(int(c[0]) ^ int(c[1])) + c[2:] + c[0]
        options = [i for i in range(16) if ((i ^ int(val,2)) & int(mask,2)) == 0]
        acceptance = int.from_bytes(packed[4*row:4*row+4], 'little')
        tails = [i for i in range(16) if (acceptance >> (2*i)) & 3]
        rows = [residual(answers[i], theta) for i in options]
        assert tails == [i for i,r in zip(options, rows, strict=True) if not any(r)]
        reject = all(any(errors('101110','000001',r)) for r in rows)
        assert not (reject and acceptance)
        live += bool(acceptance)
        blocked += reject
    assert (live, blocked) == (1080, 6400)
    print('Q board: 16384 public rows, 524288 assignments, 1080 live rows.')
    print('Fixed pair 101110 and 000001 excludes 6400 dead rows.')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
