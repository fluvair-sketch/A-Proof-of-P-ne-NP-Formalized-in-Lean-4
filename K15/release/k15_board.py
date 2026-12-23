#!/usr/bin/env python3
"""K15 only: verified first receipts, forced histories and a separate crossed clock.
Run from the project root: python3 -IB release/k15_board.py
Python 3.10+, standard library and ../fieldops.py. No network, no old checkout.
"""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Use without -O: assertions are the checks.')
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import fieldops as ff

H, L, D = 5, 15, 6
M = 1 << H
DATA, PAD = 2*M*L, 32
U = DATA + PAD             # public width; also first Y index
W, A = U + H, U + H + L   # first private source index, first AND index
USED = A + M*(H-1)
MOD = 2048


def words(n):
    return tuple(f'{i:0{n}b}' for i in range(1 << n)) if n else ('',)


YWORDS = words(H)
SUFFIXES = tuple(s for n in range(H+1) for s in words(n))


def load():
    raw = (ROOT / 'K15.json').read_bytes()
    src = json.loads(raw)
    edges = tuple(map(tuple, src['triples']))
    assert src['vertices'] == L and src['index_base'] == 0
    assert len(set(edges)) == len(edges) == L
    assert all(len(e) == len(set(e)) == 3 for e in edges)
    assert Counter(i for e in edges for i in e) == Counter({i: 3 for i in range(L)})
    return edges, sha256(raw).hexdigest()


def exactly_one(edges, offset=0):
    rows = []
    for edge in edges:
        a, b, c = (offset+i for i in edge)
        rows.append(((1, a), (1, b), (1, c)))
        for x, y in ((a, b), (a, c), (b, c)):
            rows.append(((0, x), (0, y), (0, y)))
    return tuple(rows)


def satisfies(clauses, s):
    return all(any(s[j] == str(b) for b, j in row) for row in clauses)


def audit_source(edges):
    """Scalar oracle for auditing the results, NOT available to any attempt."""
    f = exactly_one(edges)
    assert len(f) == 60 and all(len(set(row)) > 1 for row in f)
    solutions = []
    for w in words(L):
        ok = all((w[a] == '1') + (w[b] == '1') + (w[c] == '1') == 1 for a, b, c in edges)
        assert ok == satisfies(f, w)
        if ok:
            solutions.append(w)
    assert solutions == ['100000101001001']
    return tuple(solutions)


def permission(b, t, j):
    return (1-b)*M*L + t*L + j


def public(batch):
    depth = len(batch[0])
    assert len(set(batch)) == len(batch) == M and 1 <= depth <= L
    assert all(len(x) == depth and set(x) <= {'0', '1'} for x in batch)
    return ''.join('1' if j >= depth or x[j] == b else '0'
                   for b in '10' for x in batch for j in range(L)) + '0'*PAD


def enc_size(rows):
    return sum(14 + 2*sum(i for _, i in row) for row in rows)


def enc_chunk(row):
    return ''.join(str(b)*2 + '11'*i + '01' for b, i in row) + '10'


class Formula:
    """One literal layout for every batch; stream SHA256, never materialize X."""
    def __init__(self, edges):
        rows = list(exactly_one(edges, W))
        gates = []
        for t, label in enumerate(YWORDS):
            a = (int(label[0]), U)
            for k in range(1, H):
                b = (int(label[k]), U+k)
                z = (1, A+len(gates))
                gates.append((a, b, z))
                nz = (0, z[1])
                rows.extend((((1-a[0], a[1]), (1-b[0], b[1]), z),
                             (a, nz, nz), (b, nz, nz)))
                a = z
            for j in range(L):
                for b in (1, 0):
                    rows.append(((0, a[1]), (1-b, W+j), (1, permission(b, t, j))))
        assert len(gates) == USED-A and len(rows) == 60+3*len(gates)+DATA
        self.gates = tuple(gates)
        taut = ((1, 0), (0, 0), (1, 0))
        base = 2*enc_size(rows) + 4 + U
        self.align = next(k for k in range(MOD//4) if (base+28*k) % MOD == 0)
        rows.extend([taut]*self.align)
        self.rows = tuple(rows)
        assert max(j for row in rows for _, j in row) == USED-1
        assert all(len(row) == 3 and len(set(row)) > 1 for row in rows)
        h, offsets = sha256(), [0]
        for row in rows:
            part = enc_chunk(row).encode('ascii')
            h.update(part)
            offsets.append(offsets[-1]+len(part))
        self.sha, self.offsets, self.n = h.hexdigest(), offsets, offsets[-1]
        self.head = 2*self.n + 2
        self.N = self.head + U
        assert self.n == enc_size(rows) and (self.N+2) % MOD == 0
        assert (self.align, len(rows), USED, self.n, self.N) == (106, 1510, 1140, 7724558, 15450110)

    def head_bit(self, i):
        """1-based in doubled(X) || 01. Walk literal lengths, not unary strings."""
        assert 1 <= i <= self.head
        if i > 2*self.n:
            return int(i == self.head)
        index = (i-1)//2
        r = bisect_right(self.offsets, index)-1
        k = index-self.offsets[r]
        for b, j in self.rows[r]:
            if k < 2:
                return b
            if k < 2*j+4:
                return int(k != 2*j+2)
            k -= 2*j+4
        assert 0 <= k < 2
        return 1-k

    def public_edges(self):
        # The program sees just the public source part of G, not the audit result.
        edges = tuple(tuple(i-W for b, i in row) for row in self.rows[:60:4])
        assert self.rows[:60] == exactly_one(edges, W)
        return edges

    def submit(self, u, y, w):
        assert len(u) == U and len(y) == H and len(w) == L
        vals = list(u+y+w)
        for (x, i), (b, j), (_, k) in self.gates:
            assert len(vals) == k
            vals.append('1' if vals[i] == str(x) and vals[j] == str(b) else '0')
        return Word(''.join(vals), self.n-USED)

    def receipt(self, p, answer):
        assert len(p) <= USED
        return (len(answer.body) == USED and answer.zeros == self.n-USED
                and set(answer.body) <= {'0', '1'} and answer.body.startswith(p)
                and satisfies(self.rows, answer.body))


@dataclass(frozen=True)
class Word:
    """Exact run-length representation of body || 0^zeros, total length |X|."""
    body: str
    zeros: int

    def digest(self):
        # Stream every bit of the accepted answer, including the canonical tail.
        h = sha256(self.body.encode('ascii'))
        chunk = b'0'*8192
        full, partial = divmod(self.zeros, len(chunk))
        for _ in range(full):
            h.update(chunk)
        h.update(chunk[:partial])
        return h.hexdigest()


def early(g, p):
    """Even the trial Y-prefix is copied; rejection must be real, not a prefix trick."""
    assert U <= len(p) <= W
    return g.submit(p[:U], p[U:].ljust(H, '0'), '0'*L)


# Truth-table columns over the 2^15 lexical strings. They depend only on width.
ALL = (1 << (1 << L))-1
COL = tuple((ALL//((1 << r)+1)) << r for r in (1 << k for k in reversed(range(L))))


def solve_public(g):
    """Exhaust the fixed 15-bit domain in parallel on EACH call. No truth labels."""
    possible = ALL
    for a, b, c in g.public_edges():
        x, y, z = COL[a], COL[b], COL[c]
        possible &= (x | y | z) & ~(x & y | x & z | y & z)
    if not possible:
        return '0'*L
    rank = (possible & -possible).bit_length()-1
    return f'{rank:0{L}b}'


def program(t):
    """32 fixed programs: only their constant slot t differs."""
    def run(g, p):
        return g.submit(p[:U], YWORDS[t], solve_public(g))
    return run


# Fully specified level-two signature in the order of check_path.py.
# Symbols 0,1 = data, 2 = left blank, 3 = center, 4 = right blank.
SEEDS = tuple(product((0, 1), repeat=5))


@cache
def binary_rules(first, parity):
    out = [0]  # sole one-state table
    for seed in SEEDS:
        a, b, c, d = seed[2], seed[3], seed[first], seed[4]
        xor = sum(seed[j] for j in range(5) if (parity >> j) & 1) % 2
        out.extend((0, b | (a & c), 0, a, 0, d, xor, b & (a | c),
                    min(seed), xor ^ 1, d, 1, a, 1, max(seed), 1))
    assert len(out) == 513
    return bytes(out)


def submasks(n):
    k = n
    while True:
        yield k
        if not k:
            return
        k = (k-1) & n


class Reader:
    """Compute the exact support at each radius and retain only changing terms."""
    def __init__(self, g):
        self.g, self.first = g, g.head_bit(1)
        self.plans, self.masks = {}, []
        needed = {1, g.head-1, g.head}
        assert (g.head_bit(g.head-1), g.head_bit(g.head)) == (0, 1)
        exposed = set()
        for s in range(H+1):
            for d in (1, 2):
                length = g.N+s
                r = (length+2)**d
                a = r % MOD
                assert a == s**d and 2*a < MOD
                # 1-based i=N-j on data: PAD <= j <= U-1.  Low residue
                # of r+i is MOD+a-2-j, strictly larger than (2*r) mod MOD.
                assert a-2-PAD < 0 and MOD+a-2-(U-1) > 2*a
                assert all((r+i) & ~(2*r) for i in range(g.head+1, g.head+DATA+1))
                counts = [0]*5
                positions = []
                for k in submasks(2*r):
                    i = k-r
                    if i < 0:
                        counts[2] += 1
                    elif i == 0:
                        counts[3] += 1
                    elif i > length:
                        counts[4] += 1
                    elif i <= g.head:
                        needed.add(i)
                        counts[g.head_bit(i)] += 1
                    else:
                        positions.append(i-g.head-1)
                assert sum(counts)+len(positions) == 1 << (2*r).bit_count()
                assert all(DATA <= i < U+s for i in positions)
                exposed.update(i for i in positions if i < U)
                parity = sum((cnt % 2) << j for j, cnt in enumerate(counts))
                self.plans[s, d] = parity, tuple(positions)
                self.masks.append(dict(s=s, d=d, R=r, residue=a, counts=counts,
                                       permission_hits=0, post_head_0based=sorted(positions)))
        self.exposed = sorted(exposed)
        # Independent stream check for every queried bit of the encoded head.
        hits, self.lookup = sorted(needed), {}
        k, base = 0, 0
        for row in g.rows:
            chunk = enc_chunk(row)
            end = base + 2*len(chunk)
            while k < len(hits) and hits[k] <= end:
                i = hits[k]
                self.lookup[i] = int(chunk[(i-base-1)//2])
                k += 1
            base = end
        assert hits[k:] == [g.head-1, g.head]
        self.lookup.update({g.head-1: 0, g.head: 1})
        assert all(g.head_bit(i) == b for i, b in self.lookup.items())

    def signature(self, u, z):
        assert len(u) == U and len(z) <= H
        blocks = []
        for d in (1, 2):
            parity, positions = self.plans[len(z), d]
            for k in positions:
                parity ^= 1 << int(u[k] if k < U else z[k-U])
            blocks.append(binary_rules(self.first, parity))
        return b''.join(blocks)

    def report(self, u):
        return tuple(self.signature(u, z) for z in SUFFIXES)

    def direct(self, u, z):
        """Recompute all submasks, without the compiled parity plans or padding lemma."""
        g, out = self.g, []
        for d in (1, 2):
            r = (g.N+len(z)+2)**d
            parity = 0
            for k in submasks(2*r):
                i = k-r
                if i <= 0:
                    symbol = 2 if i < 0 else 3
                elif i <= g.head:
                    symbol = self.lookup[i]
                elif i <= g.N:
                    symbol = int(u[i-g.head-1])
                elif i <= g.N+len(z):
                    symbol = int(z[i-g.N-1])
                else:
                    symbol = 4
                parity ^= 1 << symbol
            out.extend(binary_rules(self.lookup[1], parity))
        assert len(out) == 1026
        return bytes(out)


def bitstr(seq):
    return ''.join(map(str, seq))


def hamming(x, y):
    return sum(a != b for a, b in zip(x, y, strict=True))


def report_data(rd, base):
    code = {sig: name for name, sig in zip('AB', dict.fromkeys(base), strict=True)}
    assert len(base) == 63 and all(len(x) == 1026 for x in base)
    distance = hamming(*code)
    assert distance == 32
    print('L2: suffix length, radius residues, XOR hits on permission bits, other post-head hits [0-based]')
    for s in range(H+1):
        rows = rd.masks[2*s:2*s+2]
        print(' ', s, [r['residue'] for r in rows], [r['permission_hits'] for r in rows],
              [r['post_head_0based'] for r in rows])
    print('L2: 63 signatures x 1026 coordinates, suffixes shortlex;',
          ''.join(code[z] for z in base), 'Hamming(A,B)', distance)
    for sig, name in code.items():
        print(' ', name, 'SHA256 (byte per coordinate)', sha256(sig).hexdigest())
    return code, dict(masks=rd.masks, profiles={v: bitstr(k) for k, v in code.items()},
                      by_suffix={z: code[x] for z, x in zip(SUFFIXES, base, strict=True)})


def replay(g, rd, base):
    """Pre-action report = all 63 full signatures and the old failed receipt.
    Expand, replay each table on a fresh list and take the union. No live test.
    """
    ids, stages, prev = {}, [], ('',)
    names = {(base, False): 0}
    tables = list(product(range(M), repeat=len(names)))
    for depth in range(1, D+1):
        start = tuple(sorted(p+b for p in prev for b in '01'))
        kept, paths = set(), []
        for table in tables:
            rest, events = list(start), []
            while len(rest) >= M:
                batch = tuple(rest[:M])
                u = public(batch)
                key = rd.report(u), g.receipt(u, early(g, u))
                slot = table[names[key]]
                ids.setdefault(batch, len(ids))
                events.append(ids[batch])
                removed = rest.pop(slot)
                assert removed == batch[slot]
            paths.append(events)
            kept.update(rest)
        prev = tuple(sorted(kept))
        stages.append(dict(depth=depth, start=start, paths=paths, union=prev))
        print('Depth', depth, 'expanded/retained', len(start), len(prev),
              'deletions per table', len(paths[0]))
    visits = sum(len(path) for stage in stages for path in stage['paths'])
    assert visits == 1088 and len(ids) == 1026
    print('One joint report on', visits, 'visits;', len(ids), 'distinct deletion batches;',
          visits*len(SUFFIXES), 'L2 calls; no early receipt.')
    return tuple(ids), stages


def losses(batches, stages, solutions):
    """Only now audit the deleted choices and actual remaining lists."""
    def live(p):
        return any(w.startswith(p) for w in solutions)
    selected, steps, indices = [], [], []
    for stage in stages:
        d = stage['depth']
        assert sum(map(live, stage['start'])) == 1
        alive = sum(map(live, stage['union']))
        assert alive == int(d < D)
        if alive:
            continue
        for t, path in enumerate(stage['paths']):
            rest, marks = list(stage['start']), []
            for step, ix in enumerate(path, 1):
                batch = batches[ix]
                assert tuple(rest[:M]) == batch
                lost = rest.pop(t)
                if live(lost):
                    assert not any(map(live, rest)) and sum(map(live, batch)) == 1
                    marks.append((step, ix))
            assert len(marks) == 1 and len(rest) == M-1
            step, ix = marks[0]
            assert step == M+1-t
            assert batches[ix] == tuple(f'{i:06b}' for i in (*range(t), *range(M, 2*M-t)))
            selected.append(batches[ix])
            steps.append(step)
            indices.append(ix)
    assert len(set(selected)) == len(set(map(public, selected))) == M
    print('First loss of the union: depth', D, 'prefix', solutions[0][:D])
    print('Last-live deletion steps (1-based, slot order):', steps)
    return selected, dict(depth=D, batch_ids=indices, step=steps, rows=selected)


def model_words(g, u, solutions):
    # All legal bodies: W must solve the 60 source rows, the 128 AND gates
    # are forced by equivalences. Enumerate every remaining Y and test G.
    candidates = (g.submit(u, y, w) for w in solutions for y in YWORDS)
    return tuple(a for a in candidates if g.receipt(u, a))


def extends(models, p):
    return int(any(w.body.startswith(p) for w in models))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def eye(n, scale=1):
    return [[scale*int(i == j) for j in range(n)] for i in range(n)]


def cross(x, y, pairing=dot):
    return [[pairing(a, b) for b in y] for a in x]


def forced(g, rd, code, selected, solutions):
    cells = [defaultdict(list) for _ in range(H)]
    T, records, witnesses = [], [], []
    for t, batch in enumerate(selected):
        u = public(batch)
        models = model_words(g, u, solutions)
        assert len(models) == 1
        witness, old = models[0], ''
        history = (rd.signature(u, ''),)
        trace = []
        for j in range(H):
            # Measurable key BEFORE release: previous bits, all actual readings
            # and the present trial-one report. No present answer or row number.
            trial = old+'1'
            history += (rd.signature(u, trial),)
            obs = old, history, g.receipt(u+trial, early(g, u+trial))
            cells[j][obs].append(t)
            one = extends(models, u+trial)
            zero = extends(models, u+old+'0')
            assert (zero+one) == 1 and not obs[-1]
            trace.append(dict(past=old, reports=''.join(code[s] for s in history),
                              live_0_1=[zero, one]))
            old += str(one)
            assert witness.body.startswith(u+old)
            history += (rd.signature(u, old),)
        assert old == YWORDS[t]
        T.append(list(map(int, old)))
        records.append(trace)
        witnesses.append(witness)
    S = [[2*b-1 for b in row] for row in T]
    signs, bits = tuple(zip(*S)), tuple(zip(*T))
    gram, pairing = cross(signs, signs), cross(signs, bits)
    assert gram == eye(H, M) and pairing == eye(H, M//2)
    summary, haar = [], []
    print('Forced history: j, classes, cell size, kernel dim, max |M_j^T S_j|, energy')
    for j, groups in enumerate(cells):
        assert len(groups) == 1 << j
        assert {len(c) for c in groups.values()} == {M >> j}
        sums = [sum(signs[j][t] for t in c) for c in groups.values()]
        assert not any(sums)
        energy = sum(Fraction(v, 2)**2 for v in signs[j])
        lam = [Fraction(2*v, M) for v in signs[j]]
        assert energy == 8 and dot(lam, bits[j]) == 1 and dot(lam, lam) == Fraction(1, 8)
        print(' ', j, len(groups), M >> j, M-len(groups), max(map(abs, sums)), energy)
        summary.append(dict(classes={p: ids for (p, _, _), ids in groups.items()},
                            sign_sums=sums, kernel_dim=M-len(groups), energy=int(energy)))
        contrasts = [[signs[j][t] if t in ids else 0 for t in range(M)] for ids in groups.values()]
        assert tuple(map(sum, zip(*contrasts))) == signs[j]
        haar.extend(contrasts)
    assert len(haar) == M-1
    assert all(dot(a, b) == 0 for i, a in enumerate(haar) for b in haar[:i])
    print('S^T S =', gram)
    print('S^T T =', pairing, '; all 31 Haar contrasts orthogonal.')
    return witnesses, dict(T=T, S=S, STS=gram, STT=pairing, histories=records, cells=summary)


def receipts(g, selected, witnesses):
    programs = [program(t) for t in range(M)]
    runs = []
    for row, batch in enumerate(selected):
        u = public(batch)
        bad = early(g, u)
        assert bad.body.startswith(u) and bad.body[W:A] == '0'*L
        assert not satisfies(g.rows[:1], bad.body) and not g.receipt(u, bad)
        first, hits, locked = None, [], [0]
        for n, run in enumerate(programs, 1):
            answer = run(g, u)
            assert answer.body.startswith(u+YWORDS[n-1])
            accepted = g.receipt(u, answer)
            hits.append(int(accepted))
            if accepted and first is None:
                first = n, answer
            # Store one-hot label from the locked return, not from a guessed slot.
            locked.append(0 if first is None else 1 << int(first[1].body[U:U+3], 2))
        assert hits == eye(M)[row] and first == (row+1, witnesses[row])
        n, answer = first
        label = int(answer.body[U:U+3], 2)
        assert locked == [0]*n + [1 << label]*(M+1-n)
        runs.append(dict(early_hit=False, hits=bitstr(hits), first=n, label=label, locked=locked,
                         accepted_body=answer.body, zero_tail=answer.zeros, accepted_sha256=answer.digest()))
    labels = [r['label'] for r in runs]
    assert Counter(labels) == Counter({i: 4 for i in range(8)})
    print('Early all-zero source rejected 32/32; real program hits 32/1024; first labels', labels)
    return runs


def scan(runs):
    # The same 16 actual parents are used across three cubes. Row indices
    # select previously verified receipts, never instructions to an attempt.
    faces = [[0, 1, 2, 3]] + [[4, 5, 6, 7] for _ in range(3)]
    ids = [[4*v+w for v in face] for w, face in enumerate(faces)]
    chosen = sum(ids, [])
    assert len(set(chosen)) == 16
    kernels = {f: [ff.total(ff.K[i ^ j] for j in range(8) if f >> j & 1)
                   for i in range(8)] for f in range(256) if f.bit_count() % 2}
    assert len(kernels) == 128

    def delta(t, n):
        r = runs[t]['locked']
        return r[n] ^ r[0]

    def pair(mask, f):
        return ff.total(kernels[f][i] for i in range(8) if mask >> i & 1)

    anchor = ids[0][0]
    scans, deadlines = [], []
    for w in (1, 2, 3):
        cube = ids[0] + ids[w]
        assert [runs[t]['label'] for t in cube] == list(range(8))
        traces = []
        for f in kernels:
            seq = [ff.total(pair(delta(t, n), f) for t in cube) for n in range(M+1)]
            assert seq[-1] == 1
            traces.append(seq)
        end = traces[0].index(1)
        assert all(seq.index(1) == end for seq in traces)
        star = [ff.total(pair(delta(t, n), delta(anchor, n)) for t in cube) if delta(anchor, n) else 0
                for n in range(M+1)]
        assert star == traces[0] and all(x == 1 for x in star[end:])
        deadlines.append(end)
        scans.append(dict(cube=cube, star=star, first_complete=end))
    assert deadlines == [30, 31, 32]
    edges = [[pair(delta(t, M), delta(anchor, M)) for t in face] for face in ids]
    relative = [[ff.K.index(v) for v in face] for face in edges]
    defect = [ff.total(relative[0]), ff.total(row[0] for row in relative)]
    assert relative == faces and defect == [0, 4]
    print('T(w,z)||w row IDs', ids, '; 16 different parents, defects', defect)
    print('128 odd fills x 3 cubes x 33 cutoffs; first complete scans', deadlines,
          '(after the early failed submission).')
    return dict(face_rows=ids, T=faces, star_edges=edges, defect=defect, scans=scans)


def control(g, rd, base, solutions):
    """Counter-control: replace the last pad zero by a PUBLIC successful-test bit.
    Only the L2 report chooses the deletion; never inspect a private assignment.
    One table suffices: in any union containing this table, its path is protected.
    """
    slot0 = program(0)
    marked = rd.report(public(YWORDS)[:-1]+'1')
    changed = {s: hamming(a, b) for s, a, b in zip(SUFFIXES, base, marked, strict=True) if a != b}
    assert changed == dict.fromkeys(words(2), 32)
    table = {base: 0, marked: 1}
    prev, stages, seen = ('',), [], Counter()
    for d in range(1, L+1):
        rest = sorted(p+b for p in prev for b in '01')
        events = []
        while len(rest) >= M:
            u = public(rest[:M])
            flag = int(g.receipt(u, slot0(g, u)))
            new_u = u[:-1]+str(flag)
            selected = table[rd.report(new_u)]
            events.append(selected)
            seen[selected] += 1
            rest.pop(selected)
        prev = tuple(rest)
        assert sum(any(w.startswith(p) for w in solutions) for p in prev) == 1
        stages.append(dict(depth=d, table_outputs=bitstr(events), retained=prev))
    valid = [w for w in prev if satisfies(exactly_one(g.public_edges()), w)]
    assert set(seen) == {0, 1} and tuple(valid) == solutions
    print('Control: slot-0 verified-hit bit in U[991], L2 distances', changed,
          '; guarded deletions', dict(seen), '; verified at depth 15', valid)
    return dict(changed=changed, stages=stages, verified=valid)


def character(a, p):
    return (-1)**((a & len(p)).bit_count())


def fmul(x, y):
    return cross(x, tuple(zip(*y)), ff.dot)


def kernel_product(D0, F, truth):
    """Reduce ONLY the integer point pairing. Neither means nor Walsh /4 reduce."""
    Dbar = [[v % 2 for v in row] for row in D0]
    kernel = [[ff.K[i ^ j] for j in range(8)] for i in range(8)]
    assert fmul(kernel, kernel) == eye(8)
    for start in (0, 8):
        left = fmul(kernel, Dbar[start:start+8])
        right = fmul([row[start:start+8] for row in F], kernel)
        assert fmul(left, right) == eye(8)
        assert [ff.dot(row, truth) for row in left] == [1]*8
    k2 = [[kernel[i % 8][j % 8] if i//8 == j//8 else 0 for j in range(16)] for i in range(16)]
    kd, fk = fmul(k2, Dbar), fmul(F, k2)
    result = fmul(kd, fk)
    kt = [ff.dot(row, truth) for row in kd]
    assert result == eye(16) and kt == [1]*16
    print('Original K:', [f'{x:03x}' for x in ff.K], '; both 8-row products = I8;')
    print(' (K2 Dbar)(Fbar K2) = I16, K2 Dbar Tbar = ones, K2 = K direct-sum K.')
    return dict(K=kernel, KD=kd, FK=fk, product=result, KDT=kt)


def noncommuting(g, points, first):
    q, times = points[:4], [0, 0, 1, 1]
    flags = [int(g.receipt(p, first if p == q[0] else early(g, p))) for p in q]
    assert flags == [1, 0, 0, 0]
    counts = [[sum(int(t == b and v == a) for t, v in zip(times, flags)) for b in range(2)] for a in range(2)]

    def avg(labels, values):
        return [sum(Fraction(v) for a, v in zip(labels, values) if a == x)/labels.count(x) for x in labels]

    x = avg(flags, avg(times, flags))
    y = avg(times, avg(flags, flags))
    assert counts == [[1, 2], [1, 0]] and x != y
    print('One guarded hit: report by time', counts, '; time then report', list(map(str, x)),
          '; reverse', list(map(str, y)))
    return dict(flags=flags, counts=counts, time_report=list(map(str, x)), report_time=list(map(str, y)))


def grid(g, rd, code, base, solutions, old_batches):
    """A separate menu on eight extra public roots of exactly the SAME G."""
    pairs, attempts, strips = [], [], []
    seen = set(old_batches)
    for i in range(4):
        # Four sorted extra pairs, not previously consulted during deletion.
        def batch(k):
            return tuple(f'{a:06b}' for a in (*range(i, i+28), k, 40, 41, 42))
        pos, neg = batch(32), batch(33)
        assert pos != neg and pos not in seen and neg not in seen
        seen.update((pos, neg))
        p, n = public(pos), public(neg)
        assert rd.report(p) == rd.report(n) == base
        yes, no = model_words(g, p, solutions), model_words(g, n, solutions)
        assert len(yes) == 1 and len(no) == 0
        w = program(28)(g, p)
        assert yes == (w,) and g.receipt(p, w)
        # Hardwire this one verified word in band i. It is NEVER adjusted to
        # another row or time. Earlier bands see no such word for this strip.
        attempts.append(w)
        pairs.append(((p, yes), (n, no)))
        strips.append(dict(positive=pos, negative=neg, accepted_body=w.body, zero_tail=w.zeros,
                           accepted_sha256=w.digest()))
    tails = {w.body[U:] for w in attempts}
    assert len(tails) == 1
    tape = tails.pop()[:3]
    assert tape == '111'
    print('Separate grid: 4 extra positive/dead batch pairs; slot 28; common tape', tape)
    points, histories, truth, Hrows = [], [], [], []
    for i, pair in enumerate(pairs):
        history = [[], []]
        for t in range(4):
            z = tape[:t]
            for side, (u, models) in enumerate(pair):
                p = u+z
                points.append(p)
                truth.append(extends(models, p))
                assert truth[-1] == 1-side
                hits = [int(g.receipt(p, w)) for w in attempts]
                assert hits == [int(not side and i == j) for j in range(4)]
                assert not g.receipt(p, early(g, p))
                cumulative = [int(any(hits[:k])) for k in range(5)]
                assert not any(cumulative[:i+1]) and cumulative[-1] == truth[-1]
                Hrows.append(cumulative)
                history[side].append([code[rd.signature(u, z)], hits[:i], cumulative[:i+1]])
            assert history[0] == history[1]
        histories.append(history[0])
        print(' strip', i, 'L2', ''.join(s for s, _, _ in history[0]), 'prior receipt hits 0;',
              'positive band', i+1, 'covers all four steps')
    assert len(set(points)) == 32
    ij = tuple(product(range(4), repeat=2))
    Gbands = [[row[j+1]-row[j] for j in range(4)] for row in Hrows]
    F = [[band[j]*int(len(p) % 4 == (U+b) % 4) for j, b in ij]
         for p, band in zip(points, Gbands)]
    D0 = [[int(k == 2*i)-int(k == 2*i+1) for k in range(32)] for i in range(16)]
    X = cross(D0, tuple(zip(*F)))
    assert X == eye(16) and [dot(row, truth) for row in D0] == [1]*16
    print('Residue 16x16 pairing:')
    for row in X:
        print(' ', bitstr(row))
    Wcols = [[band[j]*character(b, p) for j, b in ij] for p, band in zip(points, Gbands)]
    mu4 = [[sum(character(a, points[2*r])*D0[r][k] for r in range(4*i, 4*i+4))
            for k in range(32)] for i, a in ij]
    numerator = cross(mu4, tuple(zip(*Wcols)))
    walsh = [[Fraction(c, 4) for c in row] for row in numerator]
    assert walsh == eye(16)
    assert [dot(row, truth) for row in mu4] == [4*int(a == 0) for _, a in ij]
    print('Walsh 16x16 pairing = I16 exactly, off-diagonal sum of squares 0.')
    field = kernel_product(D0, F, truth)
    averages = noncommuting(g, points, attempts[0])
    return dict(strips=strips, tape=tape, joint_histories=histories, truth=truth,
                H=Hrows, G=Gbands, D=D0, F=F, DF=X, mu_times_4=mu4, W=Wcols,
                walsh_numerator=numerator, walsh=[[int(x) for x in row] for row in walsh],
                field=field, averages=averages)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit', action='store_true', help='create board.json if absent; never overwrite')
    opts = parser.parse_args()
    edges, source_sha = load()
    g = Formula(edges)
    print('K15.json SHA256', source_sha)
    print('Source: 15 vertices/15 triples, cubic, zero-based; 60 clauses;', enc_size(exactly_one(edges)), 'bits')
    print('U: permissions', DATA, '+ zeros', PAD, '= 992; Y 992..996; W 997..1011; gates 1012..1139')
    print('G: vars', USED, 'clauses', len(g.rows), 'tautologies', g.align,
          '|X|', g.n, 'head', g.head, 'N', g.N, '(N+2)/2048', (g.N+2)//MOD)
    print('G SHA256', g.sha)
    rd = Reader(g)
    base = rd.report(public(YWORDS))
    code, reports = report_data(rd, base)
    batches, stages = replay(g, rd, base)
    solutions = audit_source(edges)
    print('All 32768 public source assignments checked: exactly one effective word', solutions[0])
    selected, loss = losses(batches, stages, solutions)
    for batch in (selected[0], selected[-1]):
        u = public(batch)
        for s in range(H+1):
            z = ('10'*H)[:s]
            assert rd.direct(u, z) == rd.signature(u, z)
    print('Independent virtual submask replay: two extreme loss rows x lengths 0..5 passed.')
    witnesses, reveal = forced(g, rd, code, selected, solutions)
    runs = receipts(g, selected, witnesses)
    faces = scan(runs)
    guard = control(g, rd, base, solutions)
    crossed = grid(g, rd, code, base, solutions, batches)
    data = dict(source_sha256=source_sha, source=solutions[0], source_clauses=60,
                source_bits=enc_size(exactly_one(edges)), formula_sha256=g.sha,
                layout=dict(data=DATA, pad=PAD, Y=U, W=W, gates=A, used=USED, align=g.align,
                            clauses=len(g.rows), bits=g.n, head=g.head, N=g.N),
                L2=reports, batches=[' '.join(b) for b in batches], stages=stages, losses=loss,
                reveal=reveal, receipts=runs, faces=faces, control=guard, grid=crossed)
    raw = (json.dumps(data, indent=1)+'\n').encode('ascii')
    dest = HERE / 'board.json'
    if opts.emit and not dest.exists():
        with dest.open('xb') as out:
            out.write(raw)
    if dest.exists():
        assert dest.read_bytes() == raw, 'board.json differs from the recomputed evidence'
    print('board.json SHA256', sha256(raw).hexdigest(), 'bytes', len(raw))
    print('PASS: one K15 source, one G, two finite clocks; no claim for unbounded reports.')


if __name__ == '__main__':
    main()
