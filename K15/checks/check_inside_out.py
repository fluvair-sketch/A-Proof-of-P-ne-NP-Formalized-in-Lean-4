#!/usr/bin/env python3
"""Finite checks for Boolean triples. Run: python3 -I -B check_inside_out.py

Bit v of an eight-bit mask is R(v), where v = 4*x + 2*y + z. The supplied
Kappa entries are coordinates in GF(2^12); only field addition (XOR) is used.

B: F_2^n -> (F_2^3)^m selects one variable per port, with repeats allowed.
Variable i is bit i-1 of an assignment; block e starts at bit 3*e of a twist
or frequency. Z[u][b] denotes Z(b,u). All Walsh transforms are unnormalized.
"""

from itertools import combinations, product
from math import prod


V = range(8)
KAPPA = (0x081, 0x0FE, 0xD1A, 0x914, 0xB0F, 0x407, 0x9F5, 0x28D)
LAYER = tuple(sum(1 << v for v in V if v.bit_count() == k) for k in range(4))
EXACT_ONE = LAYER[1]
ODD = LAYER[1] | LAYER[3]


def bit(word, i):
    return (word >> i) & 1


def triple(x, y, z):
    return 4 * x + 2 * y + z


def symbol(mask):
    value = 0
    for v, kappa in enumerate(KAPPA):
        if bit(mask, v):
            value ^= kappa
    return value


def closures(mask):
    """Test each operation directly on all ordered pairs or triples."""
    points = [v for v in V if bit(mask, v)]
    meet = all(bit(mask, a & b) for a, b in product(points, repeat=2))
    join = all(bit(mask, a | b) for a, b in product(points, repeat=2))
    majority = all(bit(mask, (a & b) | (a & c) | (b & c))
                   for a, b, c in product(points, repeat=3))
    affine = all(bit(mask, a ^ b ^ c) for a, b, c in product(points, repeat=3))
    return meet, join, majority, affine


def check_local():
    assert tuple(triple(*p) for p in product((0, 1), repeat=3)) == tuple(V)
    assert len(KAPPA) == 8 and all(0 <= k < 1 << 12 for k in KAPPA)
    assert len({symbol(mask) for mask in range(256)}) == 256
    assert symbol(ODD) == 0x466 and symbol(EXACT_ONE) == 0x6EB
    print("256 distinct symbols; odd = 0x466; exact-one = 0x6EB")

    endpoints = residual = exceptions = 0
    flags = []
    for mask in range(256):
        closed = closures(mask)
        flags.append(closed)
        if bit(mask, 0) or bit(mask, 7):
            endpoints += 1
            continue
        full_layer = any(mask & layer == layer for layer in LAYER[1:3])
        assert closed[2] == (not full_layer), mask
        assert any(closed) == (not full_layer), mask
        if full_layer:
            exceptions += 1
        else:
            residual += 1  # Includes the empty relation, vacuously closed.
    assert (endpoints, residual, exceptions) == (192, 49, 15)
    totals = tuple(map(sum, zip(*flags)))
    assert totals == (122, 122, 166, 52)
    print("192 contain 000 or 111; of the rest, 49 are majority-closed and")
    print("15 contain a full weight-1 or weight-2 layer and fail all four tests.")
    print("Closure totals (meet, join, majority, ternary XOR):", totals)


def chi(a, b):
    return -1 if (a & b).bit_count() % 2 else 1


def walsh(values):
    """Apply the unnormalized Walsh matrix by binary butterflies."""
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for i in range(start, start + step):
                a, b = out[i], out[i + step]
                out[i], out[i + step] = a + b, a - b
        step *= 2
    return out


def block(word, e):
    return (word >> (3 * e)) & 7


def project(indices, x):
    return triple(*(bit(x, i - 1) for i in indices))


def transpose(ports, sigma):
    """Compute B^T sigma by parity, so repeated selections can cancel."""
    u = 0
    for e, indices in enumerate(ports):
        for j, i in enumerate(indices):
            if bit(block(sigma, e), 2 - j):
                u ^= 1 << (i - 1)
    return u


def responses(n, ports, masks):
    """Sum chi(u,x) directly over x satisfying every R_e(B_e x + b_e)."""
    images = [tuple(project(p, x) for p in ports) for x in range(1 << n)]
    z = [[] for _ in range(1 << n)]
    for b in range(8 ** len(ports)):
        good = [x for x, image in enumerate(images)
                if all(bit(r, image[e] ^ block(b, e)) for e, r in enumerate(masks))]
        for u, row in enumerate(z):
            row.append(sum(chi(u, x) for x in good))
    return z


def recover(rows):
    """Use only rows[s][u] at sigma supported on one block, including s=0."""
    # Summing over u gives a common positive factor times the local spectrum.
    # A second Walsh transform gives the truth table up to a positive scale.
    scaled = walsh(sum(row) for row in rows)
    height = max(scaled)
    assert height > 0 and all(a in (0, height) for a in scaled)
    mask = sum(1 << t for t in V if scaled[t])
    assert height * mask.bit_count() == 8 * rows[0][0]

    # Each visible s labels a single u = B_e^T s, possibly zero. The equations
    # s.t = u.x cut out B_e x + H_e, with H_e the support's orthogonal space.
    labels = {}
    for s, row in enumerate(rows):
        active = [u for u, value in enumerate(row) if value]
        assert len(active) <= 1
        if active:
            labels[s] = active[0]
    cosets = [{t for t in V if all(chi(s, t) == chi(u, x) for s, u in labels.items())}
              for x in range(len(rows[0]))]
    return mask, cosets


def check_instance(n, ports, masks):
    assert len(ports) == len(masks) > 0 and all(0 < r < 256 for r in masks)
    assert all(len(p) == 3 and all(1 <= i <= n for i in p) for p in ports)
    z = responses(n, ports, masks)
    transformed = [walsh(row) for row in z]
    local = [[sum(chi(s, t) * bit(r, t) for t in V) for s in V] for r in masks]

    # Substituting t = Bx + b separates the local sums. The remaining sum
    # over x is 2^n if B^T sigma = u, and zero otherwise.
    for sigma in range(8 ** len(ports)):
        target = transpose(ports, sigma)
        value = (1 << n) * prod(h[block(sigma, e)] for e, h in enumerate(local))
        for u, row in enumerate(transformed):
            assert row[sigma] == (value if u == target else 0), (ports, masks, u, sigma)

    for e, r in enumerate(masks):
        rows = [[row[s << (3 * e)] for row in transformed] for s in V]
        decoded, cosets = recover(rows)
        assert decoded == r
        stabilizer = {h for h in V if all(bit(r, t) == bit(r, t ^ h) for t in V)}
        for x, coset in enumerate(cosets):
            assert coset == {project(ports[e], x) ^ h for h in stabilizer}
    return z


def check_recovery():
    for mask in range(1, 256):
        check_instance(2, ((1, 2, 1),), (mask,))
    check_instance(4, ((1, 2, 3), (2, 2, 4), (3, 4, 1)), (ODD, EXACT_ONE, 0x81))

    # For x = y the nonconstant frequency 110 maps to u = 0 in both maps.
    # The two maps differ, but only by translations preserving the relation.
    equal_xy = sum(1 << v for v in V if bit(v, 2) == bit(v, 1))
    a = check_instance(3, ((1, 1, 2),), (equal_xy,))
    b = check_instance(3, ((3, 3, 3),), (equal_xy,))
    assert a == b and walsh(a[0])[6] != 0
    print("Walsh identity and singleton-block recovery passed, including u = 0.")

    majority = LAYER[2] | LAYER[3]
    a = check_instance(3, ((1, 2, 3),), (majority,))
    b = check_instance(3, ((1, 2, 3),), (majority ^ 0xFF,))
    assert a[0] == b[0] == [2 ** (3 - 1)] * 8 and a != b
    print("Majority and its complement: Z(b,0) = 4 for all b; full responses differ.")


def check_shared_variables():
    disjoint = ((1, 2, 3), (4, 5, 6))
    shared = ((1, 2, 3), (1, 5, 6))  # x4 remains a free, counted variable.
    for ports, count in ((disjoint, 9), (shared, 10)):
        odd = check_instance(6, ports, (ODD, ODD))
        assert odd[0] == [16] * 64
        exact = check_instance(6, ports, (EXACT_ONE, EXACT_ONE))
        assert exact[0][0] == count

        # Exact-one has local spectrum 3 - 2*weight(s), nowhere zero.
        # A two-port frequency survives at u = 0 exactly for equal indices.
        spectrum = walsh(exact[0])
        positions = [(1 << (3 * e + 2 - j), i)
                     for e, indices in enumerate(ports) for j, i in enumerate(indices)]
        for (p, i), (q, j) in combinations(positions, 2):
            assert (spectrum[p | q] != 0) == (i == j)
    print("Disjoint vs shared: odd always 16; exact-one at zero twist 9 vs 10.")
    print("All two-port exact-one coefficients correctly detect shared indices.")


def check_switches():
    # Exhaust all functions F on three input bits. Each input determines Y.
    for table in range(256):
        sat = table.bit_count()
        accepted = 0
        counts = [0, 0]
        for w in V:
            f = bit(table, w)
            y = 1 - f
            t = triple(1, y, y)
            assert bit(ODD, t) and bit(EXACT_ONE, t) == f
            accepted += bit(EXACT_ONE, t)
            for c in (0, 1):
                y = c & f
                t = triple(1, y, y)
                assert bit(ODD, t) and bit(EXACT_ONE, t) == 1 - (c & f)
                counts[c] += bit(EXACT_ONE, t)
        assert accepted == sat
        assert counts[0] - counts[1] == 2 * len(V) - sum(counts) == sat
    print("Both switches passed for all 256 functions; count difference = #SAT.")


def check_seams():
    count = 0
    for k in (1, 2):
        size = 1 << k
        profiles = [(a, walsh(a)) for a in product(range(3), repeat=size)]
        for a, A in profiles:
            for b, B in profiles:
                for d in range(size):
                    gain = size * sum(a[i] * b[i ^ d] for i in range(size)) - sum(a) * sum(b)
                    assert gain == sum(A[s] * B[s] * chi(s, d) for s in range(1, size))
                    count += 1
    print('Signed seam formula:', count, 'ordered profile and translation cases.')


def check_dials_and_wiring():
    for perm, codes, readers in [
        (list(V), (0x466, 0x6EB), (0x1B4, 0x13B)),
        ((0, 1, 3, 2, 4, 5, 7, 6), (0xB10, 0x2E5), (0x1B2, 0x13B))
    ]:
        k = [KAPPA[i] for i in perm]
        h = [k[t ^ 1] ^ k[t ^ 2] ^ k[t ^ 4] for t in V]
        assert (h[0] ^ k[7], h[0]) == codes
        for mask, reader in zip((ODD, EXACT_ONE), readers):
            masks = [z for z in range(4096) if all((z & h[i]).bit_count() % 2 == bit(mask, i) for i in V)]
            assert len(masks) == 16 and masks[0] == reader
    for listing, count in [('abc ade bdf cef', 3), ('abc abd ace bdf cef def', 3),
                           ('abc ade aef bce bdf cdf', 0)]:
        solutions = {''.join(map(str, w)) for w in product(range(2), repeat=6)
                     if all(sum(w[ord(c)-97] for c in t) == 1 for t in listing.split())}
        assert len(solutions) == count
        if count:
            assert solutions == {'001100', '010010', '100001'}
    print('Both kernel conventions, the readout masks and three incidence lists verified.')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    check_local()
    check_recovery()
    check_shared_variables()
    check_switches()
    check_seams()
    check_dials_and_wiring()
    print("All checks passed.")
