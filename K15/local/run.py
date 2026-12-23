"""One K15 source, chapters 5/6/7/8/10.  Python 3.10+, use -IB, not -O."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Assertions required; do not use -O')
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import fieldops as field
from reader import enc, pair, signature
from levels import descriptor, report
from q import compiled


# A one-bit control, distinct from the actual greedy and repair outputs.
ONE_BIT_CONTROL = '110000101001001'
DATA = json.loads((HERE.parent / 'K15.json').read_text(encoding='utf-8'))
N = DATA['vertices']
T = DATA['triples']
assert (N, DATA['index_base'], DATA['control'], len(T)) == (15, 0, '6EB', 15)
assert all(len(row) == 3 and all(0 <= j < N for j in row) for row in T)
F = tuple(row for x, y, z in T for row in (
    ((1, x), (1, y), (1, z)), ((0, x), (0, y), (0, y)),
    ((0, x), (0, z), (0, z)), ((0, y), (0, z), (0, z))))
TEXT = enc(F)
HEAD = pair(TEXT, '')
assert (len(F), len(TEXT), len(HEAD)) == (60, 3578, 7158)


def digest(text):
    return sha256(text.encode('ascii')).hexdigest()


def bits(row):
    return ''.join(str(int(x)) for x in row)


def hexes(row):
    return ' '.join(f'{x:03X}' for x in row)


def corner(w):
    return [4 * int(w[x]) + 2 * int(w[y]) + int(w[z]) for x, y, z in T]


def failures(w):
    return [i for i, row in enumerate(F) if not any(int(w[j]) == v for v, j in row)]


def accepts(w, cap, zero=True):
    return (len(w) == cap and set(w) <= {'0', '1'} and not failures(w)
            and (not zero or '1' not in w[N:]))


def response(f):
    return [field.total(field.K[v ^ s] for s in range(8) if (f >> s) & 1)
            for v in range(8)]


def readout(row, mask):
    return bits((h & mask).bit_count() & 1 for h in row)


def controls():
    H = response(0x16)
    odd_H = response(0x96)
    assert (H[0], odd_H[0]) == (field.enc(0x16), field.enc(0x96)) == (0x6EB, 0x466)
    assert H[0] ^ odd_H[0] == field.K[7] == 0x28D
    print('[5] Relations 16=exactly one, 96=odd weight, masks written in hex')
    print(' H16', hexes(H), '; H96', hexes(odd_H))
    for relation, expected in ((0x16, 0x13B), (0x96, 0x1B4)):
        wanted = bits((relation >> j) & 1 for j in range(8))
        masks = [m for m in range(field.Q) if readout(H, m) == wanted]
        assert len(masks) == 16 and masks[0] == expected
        print(f' H16 readout {relation:02X}: {wanted} minimum={masks[0]:03X}, count={len(masks)}')
    models, odd = [], []
    ties = Counter()
    for i in range(1 << N):
        w = f'{i:015b}'
        ids = corner(w)
        bad = failures(w)
        assert sorted({j // 4 for j in bad}) == [j for j, v in enumerate(ids) if v not in (1, 2, 4)]
        pool = [H[v] for v in ids]
        ties[field.total(pool)] += 1
        exact = readout(pool, 0x13B) == '1' * len(T)
        assert exact == (not bad)
        if exact:
            models.append(w)
        if readout(pool, 0x1B4) == '1' * len(T):
            odd.append((w, ids.count(7)))
    assert len(models) == 1 and len(odd) == 8
    truth, = models
    wrong = ONE_BIT_CONTROL
    assert truth == '100000101001001'
    assert wrong == truth[0] + str(1 - int(truth[1])) + truth[2:]
    assert failures(wrong) == [1, 14, 18]
    print(' all 32768 words; exact model', truth, '; odd models (#111):', odd)
    pools = []
    for w in (truth, wrong, '1' * N):
        ids = corner(w)
        pool = [H[v] for v in ids]
        pools.append(pool)
        print(' word', w, 'packed', hexes(field.packword(w)), 'corner IDs', bits(ids))
        print(' H16', hexes(pool), f'XOR={field.total(pool):03X}')
        print(' 13B/1B4', readout(pool, 0x13B), readout(pool, 0x1B4), 'bad CNF rows', failures(w))
    diff = [x ^ y for x, y in zip(*pools[:2], strict=True)]
    assert [i for i, d in enumerate(diff) if d] == [0, 3, 4]
    print(' H16 truth XOR wrong:', hexes(diff), f'XOR={field.total(diff):03X}')
    print(' #assignments sharing true aggregate XOR (not a verifier):', ties[field.total(pools[0])])
    return models, wrong


def native(p):
    return report(HEAD + p)


A, B = native(''), native('1')
assert A != B
NAMES = {A: 'A', B: 'B'}


def name(p):
    return NAMES[native(p)]


def reader_audit(truth, wrong):
    print('[6] Prefix tree, cap=15; pair length=7158+depth')
    # Count all names, not just the two seen on a preferred path.
    counts = Counter(name(''.join(w)) for d in range(N+1) for w in product('01', repeat=d))
    assert sum(counts.values()) == (1 << (N+1)) - 1
    print(' all 65535 prefix names:', dict(counts))
    # Audit the submask shortcut against the literal reader on actual inputs.
    for p in ('', '0', '1', '00', '01', '10', '11', '001', '0010', '0011',
              truth[:13], wrong[:13], truth, wrong, '0' * N, '0' * len(TEXT)):
        assert signature(pair(TEXT, p)) == native(p)
    for sig, label in NAMES.items():
        p = '' if label == 'A' else '1'
        print('', label, descriptor(HEAD+p), '#ones', sum(sig), 'SHA256', digest(bits(sig)))
    print(' unequal A/B coordinates', sum(a != b for a, b in zip(A, B, strict=True)))
    print(' i   trial0          trial1          live(0,1) names(0,1) next')
    path = {sig: '' for sig in NAMES}
    for i, b in enumerate(truth):
        trials = [truth[:i] + c for c in '01']
        live = bits(truth.startswith(p) for p in trials)
        assert live == ('10' if b == '0' else '01')
        assert all(native(p) == signature(pair(TEXT, p)) for p in trials)
        assert not accepts(truth[:i].ljust(N, '0'), N)  # no earlier stop
        path[native(trials[0])] += b
        print(f' {i:2}  {trials[0]:15} {trials[1]:15} {live}        {name(trials[0])+name(trials[1])}         {b}')
    changes = {NAMES[k]: sum(x != y for x, y in zip(s, s[1:])) for k, s in path.items()}
    assert max(changes.values()) == 1
    print(' trial-0 required subsequences', {NAMES[k]: s for k, s in path.items()}, 'switches', changes)
    assert name('0') == name('10') and truth[:2] == '10'
    # Post-return character test, no address supplied to the solver.
    delta = int(truth, 2) ^ int(wrong, 2)
    corr = sum((-1) ** ((delta & i).bit_count() & 1) for i in range(1 << N))
    assert corr == 0
    print(' post-return bit i=1 separates; full Walsh cross sum', corr, 'self', 1 << N)


def frontier(keep_one):
    """Only generated prefixes compete. No truth test before the final leaves."""
    retained, trace = [''], []
    for depth in range(1, N+1):
        cells = {}
        for p in sorted(retained):
            for b in '01':
                q = p + b
                cells.setdefault(native(q), []).append(q)
        retained = [g[-1] for g in cells.values() if keep_one or len(g) == 1]
        trace.append((depth, list(cells.values()), retained))
        if not retained:
            break
    hit = next((p for p in retained if accepts(p, N)), None)
    return hit, trace


def case_iv(truth, wrong):
    print('[7] Case IV: post-audit of the one-bit control and generated frontiers')
    j = next(i for i in range(1, N+1) if not truth.startswith(wrong[:i]))
    plus, minus = truth[:j], wrong[:j]
    assert (j, plus, minus) == (2, '10', '11') and native(plus) == native(minus)
    marks = bits(wrong.startswith(p) for p in (plus, minus))
    checked = bits(accepts(wrong, N) and wrong.startswith(p) for p in (plus, minus))
    print(' control first dead depth', j, 'opposite endpoints', plus, minus, 'raw/verified marks', marks, checked)
    assert marks == '01' and checked == '00'
    for keep in (False, True):
        hit, trace = frontier(keep)
        assert hit is None and not accepts('1' * N, N)
        first = next(row for row in trace if not any(truth.startswith(q) for q in row[2]))
        assert first == (2, [['00', '01', '10', '11']], ['11'] if keep else [])
        assert trace[0] == (1, [['0'], ['1']], ['0', '1'])
        print(' ', 'last representative' if keep else 'singletons only', 'first loss', first,
              'stopped depth', trace[-1][0], 'final retained', trace[-1][2], 'verified', hit)
    return plus, minus


def seal(cap, zero):
    """Restart at epsilon; descend on the first child whose full name is new."""
    done, rules = {}, []
    sig = lru_cache(maxsize=None)(native)
    while sig('') not in done:
        p = ''
        while True:
            children = [p+'0', p+'1'] if len(p) < cap else []
            new = next((c for c in children if sig(c) not in done), None)
            if new is not None:
                p = new
                continue
            if not children and accepts(p, cap, zero):
                return p, rules, sig.cache_info().misses
            assert sig(p) not in done
            i = len(rules)
            done[sig(p)] = i
            rules.append(dict(id=i, p=p, name=name(p), children=[done[sig(c)] for c in children]))
            break
    return None, rules, sig.cache_info().misses


def verify(archive, zero):
    cap, anchor = archive['cap'], archive['anchor']
    assert accepts(anchor, cap, zero)
    assigned = {}
    for i, row in enumerate(archive['rules']):
        p, ch = row['p'], row['children']
        assert i == row['id'] and name(p) == row['name'] and native(p) not in assigned
        if ch:
            assert len(p) < cap and len(ch) == 2
            for b, previous in zip('01', ch, strict=True):
                assert 0 <= previous < i and assigned[native(p+b)] == previous
        else:
            assert len(p) == cap and not accepts(p, cap, zero)
        assigned[native(p)] = i
    assert assigned[native('')] == archive['root_id'] == len(assigned)-1


def closure(truth, cap):
    ret, rules, queried = seal(cap, True)
    assert ret is None and len(rules) == 2
    assert rules[0]['p'] == '0' * cap and rules[1]['p'] == '001'
    data = dict(cap=cap, anchor=truth.ljust(cap, '0'), root_id=len(rules)-1,
                queried=queried, rules=rules)
    verify(data, True)
    if cap > N:
        # Legacy convention ignores unused bits. Separately run that search.
        assert seal(cap, False) == (ret, rules, queried)
        verify(data, False)
        alt = data['anchor'][:-1] + '1'
        assert accepts(alt, cap, False) and not accepts(alt, cap, True)
    print(' cap', cap, 'queried distinct prefixes', queried, 'registered', len(rules), 'ret', ret)
    for r in rules:
        p = r['p']
        print('  #', r['id'], '0^'+str(len(p)) if '1' not in p else p, r['name'], 'references', r['children'])
    print('  epsilon =', name(''), 'anchor =', truth, '+', cap-N, 'zeros')
    return data


def tau(p):
    # A deliberately specified finite JOINT report, NOT level two alone.
    r = (len(p) + 2) % 3
    extra = p.ljust(2, '0')[1] + p.rjust(r, '0')[-r:] if r else ''
    return native(p), r, extra


def template(truth, wrong):
    pos, neg = truth[:13], wrong[:13]
    suffix = ('', '0', '1', '00', '01', '10', '11')
    nodes = [root+s for root in (pos, neg) for s in suffix]
    assert tau(pos) == tau(neg) and len(set(map(tau, nodes))) == 13
    print(' tau=(L2,r,extra), NOT bare L2. suffix order epsilon,0,1,00,01,10,11')
    groups = []
    for root in (pos, neg):
        group = [root+s for s in suffix]
        names = ''.join(map(name, group))
        labels = [f'{name(p)}:{tau(p)[1]}:{tau(p)[2]}' for p in group]
        truths = bits(truth.startswith(p) for p in group)
        assert len(set(labels)) == 7
        if root == neg:
            assert truths == '0000000' and all(failures(p) for p in group[3:])
        else:
            assert truths == '1100100' and accepts(root+'01', N)
        groups.append(dict(p=root, native=names, joint=labels, truth=truths))
        print(' ', root, names, truths, labels)
    # Distinct variables a..g: four leaves, two parents and the dead root.
    # Anchor FIRST, then root, children and leaves for field packing.
    inverse = []
    for a, b, c, d, e, f, g in product((0, 1), repeat=7):
        rules = [1 ^ g, g ^ (e | f), e ^ (a | b), f ^ (c | d), a, b, c, d]
        packet = field.enc(sum(r << i for i, r in enumerate(rules)))
        assert packet != 0
        inverse.append(field.inv(packet))
    assert field.total(inverse) == 0xC84
    print(' 128 nonzero anchor-first packets; inverse ANF top coefficient', hexes([field.total(inverse)]))
    return groups


def main():
    assert sys.argv[1:] in ([], ['--emit'])
    print('K15: 15 bits, 15 triples, 60 clauses; |F|', len(TEXT), 'ASCII SHA256', digest(TEXT))
    models, wrong = controls()
    truth, = models
    reader_audit(truth, wrong)
    plus, minus = case_iv(truth, wrong)
    endpoints = [('1', True), ('0', False), (plus, True), (minus, False),
                 (truth[:13], True), (wrong[:13], False), (truth, True), (wrong, False)]
    qsig = compiled(F, models, endpoints)
    print('[10] Bare level-2 seal (no extra depth label)')
    runs = [closure(truth, cap) for cap in (N, len(TEXT))]
    packed = [field.enc(b | ((a ^ (b | b)) << 1) | ((1 ^ a) << 2))
              for a, b in product((0, 1), repeat=2)]
    assert all(packed)
    print(' rule-order packets for (A,B)=00,01,10,11:', hexes(packed))
    groups = template(truth, wrong)
    data = dict(source='K15.json', formula_bits=len(TEXT), formula_sha256=digest(TEXT),
                truth=truth, wrong=wrong, native_reports={label: bits(sig) for sig, label in NAMES.items()},
                compiled_Q_report=bits(qsig), bare_seals=runs, joint_template=groups)
    archive = HERE / 'seal.json'
    buf = (json.dumps(data, indent=1) + '\n').encode('ascii')
    if sys.argv[1:]:
        with archive.open('xb') as out:
            out.write(buf)
    assert archive.read_bytes() == buf
    for item in json.loads(archive.read_bytes())['bare_seals']:
        verify(item, True)
    print('PASS: finite checks only. No all-level claim.')


if __name__ == '__main__':
    main()
