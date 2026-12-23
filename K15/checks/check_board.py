"""Checks for the board compiler and the nine-point example of Chapter 2.

Uses only the Python standard library. The two-state evaluation uses exact
closed formulas for each of the sixteen truth tables. We also compare these
formulas to direct triangular evaluation on every short initial word.
"""
from collections import Counter
from itertools import combinations, product


def require(condition, what):
    if not condition:
        raise AssertionError(what)


def local_checks():
    for x, y, z in product(range(2), repeat=3):
        accepted = any(len({x, y, h}) == 2 and len({1-h, z, 0}) == 2 for h in (0, 1))
        require(accepted == bool(x or y or z), 'clause conversion')
    for a, b, c, d, e, f in product(range(2), repeat=6):
        u, v, w = a ^ b, c ^ d, e ^ f
        penalties = [(u ^ h) + (v ^ h) + (w ^ h) + (1 ^ c ^ e ^ r) + (d ^ f ^ r)
                     for h, r in product(range(2), repeat=2)]
        require(min(penalties) == 1 + (u != v == w), 'five-row gadget')
    print('Clause equivalence: 8 inputs; five-row gadget: 64 principal assignments.')


def step(rule, a, b):
    return (rule >> (2*a + b)) & 1


def direct(rule, bits):
    while len(bits) > 1:
        bits = [step(rule, x, y) for x, y in zip(bits, bits[1:])]
    return bits[0]


def evaluate(rule, radius, at, symbols):
    if rule in (0, 15):
        return int(rule == 15)
    if rule in (3, 12):
        return at(-radius)
    if rule in (5, 10):
        return at(radius)
    if rule in (8, 14):
        return (min if rule == 8 else max)(symbols)
    if rule in (1, 7):
        return direct(rule, [at(j) for j in (-1, 0, 1)])
    if rule in (2, 11):
        return step(rule, at(radius-1), at(radius))
    if rule in (4, 13):
        return step(rule, at(-radius), at(1-radius))
    require(rule in (6, 9), 'unclassified rule')
    result = int(rule == 9)
    mask = j = 2*radius
    while True:
        result ^= at(j-radius)
        if j == 0:
            return result
        j = (j-1) & mask


def audit_rules():
    count = 0
    for radius in range(1, 6):
        for bits in product(range(2), repeat=2*radius+1):
            for rule in range(16):
                got = evaluate(rule, radius, lambda i: bits[i+radius], set(bits))
                require(got == direct(rule, bits), 'short triangular evaluation')
                count += 1
    print('Direct short-word comparisons:', count)


def signature(word):
    output = []
    for exponent in (1, 2):
        radius = (len(word)+2)**exponent
        for zero, one, left, origin, right in product(range(2), repeat=5):
            def at(j):
                if j < 0:
                    return left
                if j == 0:
                    return origin
                if j > len(word):
                    return right
                return (zero, one)[int(word[j-1])]
            # Both digits occur in the public header, and both blanks occur.
            symbols = {zero, one, left, origin, right}
            for rule in range(16):
                output.append(evaluate(rule, radius, at, symbols))
    return tuple(output)


def square():
    points = [(3*i+j,) + tuple(int(i == c) for c in range(8))
              for i, j in product(range(3), repeat=2)]
    rows = sorted([(3*i, 3*i+1, 3*i+2) for i in range(3)] + [(i, i+3, i+6) for i in range(3)])
    signs = []
    for row in rows:
        # Each vector is a unit vector. In any extension, dot products are 0 or 1.
        values = {int(points[i][1:] == points[j][1:]) for i, j in combinations(row, 2)}
        require(len(values) == 1, 'geometry')
        signs.append(values.pop())
    prefix = ''.join('1'*a + '0' for a in (4, 9, 6))
    prefix += ''.join(f'{a:04b}' for point in points for a in point)
    prefix += ''.join(f'{i:04b}' for row in rows for i in row)
    words = [prefix + f'{j:04b}' for j in range(9)]
    require(len(words[0]) == 422, 'encoding length')
    types = {signature(word) for word in words}
    require(len(types) == 1 and len(next(iter(types))) == 1024, 'two-state types')
    def score(v):
        return sum(v[i] ^ v[j] ^ v[k] ^ b for (i, j, k), b in zip(rows, signs))
    dist = Counter(score(v) for v in product(range(2), repeat=9))
    typed = min(score([a]*9) for a in (0, 1))
    require(min(dist) == 1 and typed == 3, 'optima')
    print('Nine points: 422 bits, 1 level-two type, free optimum 1, typed optimum 3.')
    print('Error histogram:', dict(sorted(dist.items())))


if __name__ == '__main__':
    local_checks()
    audit_rules()
    square()
    print('All finite checks passed.')
