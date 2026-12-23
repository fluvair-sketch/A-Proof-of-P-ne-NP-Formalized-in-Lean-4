"""Ch. 8: one compiled Q formula, evaluated on every actual (z,w) pair.

All variable indices start at zero.  Internally literal j is positive and ~j
is negative; at serialization both go back to the reader's (value,index).
"""
from hashlib import sha256
from itertools import product

from levels import descriptor, report
from reader import enc, signature


def code(p, m):
    assert len(p) <= m and set(p) <= {'0', '1'}
    raw = ('1' * len(p)).ljust(m, '0') + p.ljust(m, '0')
    return ''.join('0100' if b == '1' else '0010' for b in raw)


def index(x):
    return x if x >= 0 else ~x


def B(w):
    x, y, z, t = map(int, w)
    return (1 ^ x) & (1 ^ y), (1 ^ z) & (1 ^ t), x & z, x & t, y & z, y & t


def terminal():
    # Independent 16-row check. Coordinates and masks read left to right.
    rows = []
    for a in (0, 1):
        hits, counts = [], [0] * 4
        for bits in product('01', repeat=4):
            w = ''.join(bits)
            r = list(B(w))
            r[0] ^= a
            u, v = (sum(x * int(b) for x, b in zip(r, mask, strict=True)) & 1
                    for mask in ('100110', '011101'))
            counts[2 * u + v] += 1
            if not any(r):
                hits.append(w)
        rows.append((hits, counts))
    assert rows[0] == ([], [0, 6, 6, 4])
    assert rows[1][0] == ['0001', '0010', '0011']
    return rows


class Board:
    """Tiled prefix, verifier on all source clauses, and terminal B=theta."""
    def __init__(self, F, m):
        assert m == 15  # explicitly the canonical board, not the long padded one
        self.m = m
        self.z = list(range(8 * m, 9 * m))
        self.w = list(range(9 * m, 9 * m + 4))
        self.n = 9 * m + 4
        self.rows = []
        self.ops = []
        raw = []
        for i in range(2 * m):
            a, b, c, d = range(4 * i, 4 * i + 4)
            self.add(~a); self.add(~d); self.add(b, c); self.add(~b, ~c)
            raw.append(b)
        checks = []
        for row in F:
            a, b, c = (self.z[i] if val else ~self.z[i] for val, i in row)
            checks.append(self.OR(self.OR(a, b), c))
        ok = checks[0]
        for check in checks[1:]:
            ok = self.gate(ok, check)
        for i, (h, d, z) in enumerate(zip(raw[:m], raw[m:], self.z, strict=True)):
            if i:
                self.add(~h, raw[i-1])
            self.add(h, ~d)
            mis = self.gate(h, self.gate(d, z, xor=True))
            ok = self.gate(ok, ~mis)
        self.a = ok
        x, y, z, t = self.w
        self.B = [self.gate(l, r) for l, r in
                  ((~x, ~y), (~z, ~t), (x, z), (x, t), (y, z), (y, t))]
        self.add(~ok, self.B[0]); self.add(ok, ~self.B[0])
        for u in self.B[1:]:
            self.add(~u)
        # A tautological (x0,!x0,x0) adds exactly 14 formula bits.
        self.padding = 0
        own = sum(14 + 2 * sum(map(index, row)) for row in self.rows)
        while (2 * own + 4 + 8 * m) % 1024:
            self.add(0, ~0, 0)
            own += 14
            self.padding += 1
            assert self.padding < 256
        self.text = enc(tuple((int(v >= 0), index(v)) for v in row) for row in self.rows)
        assert own == len(self.text)
        self.head = self.text.replace('0', '00').replace('1', '11') + '01'
        assert (len(self.head) + 8 * m + 2) % 1024 == 0

    def add(self, *row):
        self.rows.append(row + (row[-1],) * (3 - len(row)))

    def OR(self, x, y):
        return ~self.gate(~x, ~y)

    def gate(self, x, y, xor=False):
        z = self.n
        self.n += 1
        self.ops.append((z, x, y, xor))
        if xor:
            self.add(x, y, ~z); self.add(x, ~y, z)
            self.add(~x, y, z); self.add(~x, ~y, ~z)
        else:
            self.add(~x, ~y, z); self.add(~z, x); self.add(~z, y)
        return z

    def fill(self, public, private, mask):
        """Bit plane j has one lane for each private assignment z || w."""
        vals = [mask if b == '1' else 0 for b in public] + private

        def read(j):
            return vals[j] if j >= 0 else mask ^ vals[~j]

        for z, x, y, xor in self.ops:
            assert z == len(vals)
            l, r = read(x), read(y)
            vals.append(l ^ r if xor else l & r)
        assert len(vals) == self.n
        sat = mask
        for x, y, z in self.rows:
            sat &= read(x) | read(y) | read(z)
        return vals, sat


def plane(j, width):
    """j-th low bit of each row number, for 0 <= row < 2**width."""
    h = 1 << j
    value = ((1 << h) - 1) << h
    for k in range(j + 1, width):
        value |= value << (1 << k)
    return value


def compiled(F, models, endpoints):
    m = 15
    G = Board(F, m)
    width = m + 4
    count = 1 << width
    mask = (1 << count) - 1
    private = [plane(j, width) for j in reversed(range(width))]
    x, y, z, t = private[-4:]
    direct = [(mask ^ x) & (mask ^ y), (mask ^ z) & (mask ^ t), x & z, x & t, y & z, y & t]
    rows = terminal()
    print('[8] Q: z=15 bits, w=4 bits; directions 100110,011101; bins 00 01 10 11')
    print(' terminal a=0,1 (solutions, bin counts):', rows)
    print(' G variables, clauses, padding clauses, public bits, |G|, |pair|:',
          G.n, len(G.rows), G.padding, 8*m, len(G.text), len(G.head) + 8*m)
    print(' G ASCII SHA256', sha256(G.text.encode()).hexdigest())
    # The first eight rows are the four pairs of interest.  Also test both
    # branches at every bit on the actual model path, removing duplicates.
    targets = dict(endpoints)
    for i, b in enumerate(models[0]):
        for trial in '01':
            expected = targets.setdefault(models[0][:i]+trial, b == trial)
            assert expected == (b == trial)
    assert len(targets) == 32 and sum(targets.values()) == 15
    first = None
    for p, positive in targets.items():
        public = code(p, m)
        query = G.head + public
        sig = report(query)
        if first is None:
            first = sig
            print(' Q descriptor', descriptor(query), 'ASCII signature SHA256',
                  sha256(''.join(map(str, sig)).encode()).hexdigest())
        assert sig == first == signature(query)
        vals, sat = G.fill(public, private, mask)
        a = vals[G.a]
        assert [vals[i] for i in G.B] == direct
        r = direct.copy()
        r[0] ^= a
        eu = r[0] ^ r[3] ^ r[4]
        ev = r[1] ^ r[2] ^ r[3] ^ r[5]
        counts = [q.bit_count() for q in
                  (mask ^ (eu | ev), (mask ^ eu) & ev, eu & (mask ^ ev), eu & ev)]
        assert sum(counts) == count
        assert sat == mask ^ (r[0] | r[1] | r[2] | r[3] | r[4] | r[5])
        good = [int(w, 2) for w in models if w.startswith(p)]
        assert a == sum(0xFFFF << (v << 4) for v in good)
        assert sat == sum(0x000E << (v << 4) for v in good)
        assert bool(sat) == positive
        if not positive:
            assert (eu | ev) == mask
            assert counts == [n << m for n in rows[0][1]]
        else:
            lane = (good[0] << 4) | 1
            assert sat >> lane & 1
            if p == '10':
                full = ''.join(str(value >> lane & 1) for value in vals)
                assert full.startswith(public + models[0] + '0001')
                assert all(any((full[index(j)] == '1') == (j >= 0) for j in c) for c in G.rows)
                print(' full Q+ assignment for p=10 (public || z || w || gates):', full)
        if (p, positive) in endpoints:
            print(' ', p, 'a=1 lanes', a.bit_count(), 'accepted', sat.bit_count(), 'bins', counts)
    print(' including all 30 path trials: 32 prefixes (15 live, 17 dead)')
    print(' matching compiled level-2 coordinates:', len(first), '; checked lanes:', len(targets)*count)
    return first
