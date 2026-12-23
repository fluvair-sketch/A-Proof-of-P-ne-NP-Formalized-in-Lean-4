"""A parsimonious compiler. CNF literals are signed 1-based; board labels are 0-based."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / 'K15.json').read_text())
K15 = [tuple(e) for e in DATA['triples']]
assert (DATA['vertices'], DATA['index_base'], int(DATA['control'], 16)) == (15, 0, 0x6EB)


def bits(x, n):
    return tuple(x >> i & 1 for i in range(n))


def one(rows, x):
    return all(x[a] + x[b] + x[c] == 1 for a, b, c in rows)


def structure(rows, n, ports=0):
    """Last `ports` labels have degree one; all others have degree three."""
    degree, pairs, adj = Counter(), set(), [set() for _ in range(n)]
    for row in rows:
        assert len(row) == len(set(row)) == 3 and 0 <= min(row) <= max(row) < n
        degree.update(row)
        for u, v in combinations(sorted(row), 2):
            assert (u, v) not in pairs  # linear, hence no repeated rows
            pairs.add((u, v))
            adj[u].add(v)
            adj[v].add(u)
    assert [degree[i] for i in range(n)] == [3]*(n-ports) + [1]*ports
    seen, queue = {0}, [0]
    for u in queue:
        for v in adj[u] - seen:
            seen.add(v)
            queue.append(v)
    assert len(seen) == n


# Internal order 0,1,z,4,...,14; then p0,p1,p2. Preserve row/port order.
REWIRE = {1: 14, 2: 15, 8: 16, 5: 2, 6: 2, 7: 2}
CUT = [tuple(REWIRE[i] if v in (2, 3) else v - (v > 3) for v in row)
       for i, row in enumerate(K15)]
INNER = (bits(0x24A1, 14), bits(0x1448, 14))


def clause(a, b, c, s, t, z, u, w):
    return [(a, s, t), (s, b ^ 1, z), (t, c ^ 1, u), (t, b, w)]


def extension(a, b, c):
    s, t = (1-a)*b, (1-a)*(1-b)*c
    return s, t, b-s, c-t, 1-b-t


class Reduction:
    def __init__(self, n, cnf):
        assert n >= 0
        self.n, self.cnf = n, [tuple(c) for c in cnf]
        self.mid = [(0, 0, 1)] + [(2*i, 2*i+1, 0) for i in range(1, n+1)]
        self.inputs = []
        self.nmid = 2 + 2*n
        for c in self.cnf:
            assert len(c) <= 3 and all(1 <= abs(lit) <= n for lit in c)
            if not c:
                self.mid.append((0, 0, 0))
                continue
            pad = c + (c[-1],)*(3-len(c))
            abc = tuple(2*abs(lit) + (lit < 0) for lit in pad)
            self.inputs.append(abc)
            self.mid.extend(clause(*abc, *range(self.nmid, self.nmid+5)))
            self.nmid += 5
        # Three adjacent replicas of every row; give every occurrence its own label.
        self.orig = [v for e in self.mid for _ in range(3) for v in e]
        self.copies = [[] for _ in range(self.nmid)]
        for j, v in enumerate(self.orig):
            self.copies[v].append(j)
        self.rows = [(j, j+1, j+2) for j in range(0, len(self.orig), 3)]
        self.blocks = []
        for ids in self.copies:
            k = len(ids)
            assert k and k % 3 == 0
            for shift in (0, 1):
                for j in range(shift, k, 3):
                    p = tuple(ids[(j+i) % k] for i in range(3))
                    start = len(self.orig) + 14*len(self.blocks)
                    site = tuple(range(start, start+14)) + p
                    self.rows.extend(tuple(site[v] for v in e) for e in CUT)
                    self.blocks.append(p)
        self.size = len(self.orig) + 14*len(self.blocks)
        h = len(self.mid)
        assert len(self.blocks) == 6*h and self.size == len(self.rows) == 93*h

    def sat(self, x):
        return all(any(x[abs(l)-1] == (l > 0) for l in c) for c in self.cnf)

    def intermediate(self, x):
        assert len(x) == self.n and all(v in (0, 1) for v in x)
        y = [0, 1] + [b for a in x for b in (a, 1-a)]
        for a, b, c in self.inputs:
            y.extend(extension(y[a], y[b], y[c]))
        return tuple(y)

    def lift(self, x):
        y = self.intermediate(x)
        w = [y[i] for i in self.orig]
        for a, b, c in self.blocks:
            assert w[a] == w[b] == w[c]
            w.extend(INNER[w[a]])
        return tuple(w)

    def project(self, w):
        assert len(w) == self.size and all(v in (0, 1) for v in w) and one(self.rows, w)
        y = tuple(w[c[0]] for c in self.copies)
        assert all(w[j] == y[i] for j, i in enumerate(self.orig)) and one(self.mid, y)
        x = y[2:2+2*self.n:2]
        assert self.sat(x) and self.intermediate(x) == y and self.lift(x) == w
        return x


def sample_cnf():
    out = []
    for row in K15:
        a, b, c = (v+1 for v in row)
        out.extend([(a, b, c), (-a, -b), (-a, -c), (-b, -c)])
    return out


def check_reduction():
    structure(K15, 15)
    structure(CUT, 17, ports=3)
    masks = [sum(1 << v for v in row) for row in CUT]
    good = [x for x in range(1 << 17) if all((x & t).bit_count() == 1 for t in masks)]
    assert [bits(x, 17) for x in good] == [INNER[p] + (p,)*3 for p in (0, 1)]
    print('cut (p0,p1,p2 ; inner mask), all 131072 tested:', [(bits(x, 17)[14:], hex(x & 16383)) for x in good])
    for a, b, c in product(range(2), repeat=3):
        fills = [v for v in product(range(2), repeat=5) if one(clause(a, b, c, *v), (0, 1))]
        assert fills == ([extension(a, b, c)] if a or b or c else [])
    cases = [(0, []), (0, [()]), (2, [(1,)]), (1, [(1,), (-1,)]),
             (3, [(1, -1, 1), (2, 2), (-2, 1)]), (4, [(1, 1), (-3,), (-3,)])]
    for n, cnf in cases:
        r = Reduction(n, cnf)
        structure(r.rows, r.size)
        for x in product(range(2), repeat=n):
            w = r.lift(x)
            assert one(r.rows, w) == r.sat(x)
            if r.sat(x):
                assert r.project(w) == x
    print('clause: checked 8*32 local words; edge cases:', len(cases))
    r = Reduction(15, sample_cnf())
    structure(r.rows, r.size)
    print('input CNF (bits, clauses), middle (bits, rows), copies, blocks, final (bits, rows):',
          (r.n, len(r.cnf)), (r.nmid, len(r.mid)), len(r.orig), len(r.blocks), (r.size, len(r.rows)))
    accepted = []
    for i in range(1 << 15):
        x = bits(i, 15)
        assert r.sat(x) == one(K15, x) == one(r.mid, r.intermediate(x))
        if r.sat(x):
            w = r.lift(x)
            assert r.project(w) == x  # includes lift(project(w)) == w, bit for bit
            accepted.append(i)
            print('roundtrip x, weights x/y/w, ports checked:', hex(i),
                  (sum(x), sum(r.intermediate(x)), sum(w)), 3*len(r.rows))
            print('SHA256(bytes(w)), one byte per bit:', sha256(bytes(w)).hexdigest())
    assert accepted == [0x4941]


if __name__ == '__main__':
    check_reduction()
