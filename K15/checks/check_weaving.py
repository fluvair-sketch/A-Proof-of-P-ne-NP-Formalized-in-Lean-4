"""Finite checks for the Cauchy kernel, common faces, and weaving bounds.

Integers encode binary vectors, with XOR as addition. The field and face
checks use all eight names. The list checks exhaust all binary subspaces
for left dimension two and label dimensions two and three.
"""

from collections import Counter
from collections.abc import Iterable, Iterator
from functools import reduce
from itertools import combinations, product
from math import factorial, prod
from operator import xor

MODULUS = 0x1053  # X^12 + X^6 + X^4 + X + 1
ORDER = 1 << 12
ZETA = 2  # Residue class of X
NAMES = range(8)
LEFT_DIM = 2


def require(condition: bool, message: str) -> None:
    """Keep checks active even when Python optimization is enabled."""
    if not condition:
        raise AssertionError(message)


def subset_sums(vectors: Iterable[int]) -> list[int]:
    """Return all binary sums in subset-mask order, retaining duplicates."""
    sums = [0]
    for vector in vectors:
        sums += [s ^ vector for s in sums]
    return sums


def multiply(x: int, y: int) -> int:
    """Multiply binary polynomials modulo the chosen degree-twelve polynomial."""
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & ORDER:
            x ^= MODULUS
    return result


def power(x: int, exponent: int) -> int:
    """Raise a residue to a nonnegative integer power."""
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, x)
        x = multiply(x, x)
        exponent >>= 1
    return result


def checked_kernel() -> list[int]:
    """Certify the field and compute kappa in XOR-compatible name order."""
    # Exhibiting an inverse for every nonzero residue proves irreducibility.
    inverse = [power(x, ORDER - 2) for x in range(ORDER)]
    require(all(multiply(x, inverse[x]) == 1 for x in range(1, ORDER)),
            "A nonzero residue is not a unit")
    field = [t for t in range(ORDER) if power(t, 8) == t]
    require(len(field) == 8, "Wrong number of Frobenius fixed points")
    require(all(field[i ^ j] == field[i] ^ field[j] for i, j in product(NAMES, repeat=2)),
            "The subfield indexing is not additive")
    # The only proper intermediate degrees over F8 are one and two.
    require(all(power(x, 64) != x for x in (ZETA, multiply(ZETA, ZETA))),
            "Expected relative degree four for zeta and its square")
    numerator = power(ZETA, 8) ^ ZETA
    kernel = [multiply(numerator, inverse[ZETA ^ t]) for t in field]
    sums = subset_sums(kernel)
    require(len(set(sums)) == 256 and sums[-1] == 1,
            "The kernel entries must be independent with sum one")
    print(f"GF(4096): modulus {MODULUS:#x}, zeta = {ZETA:#x}")
    print("F8:   ", " ".join(f"{x:03x}" for x in field))
    print("kappa:", " ".join(f"{x:03x}" for x in kernel))
    return kernel


def check_fillings(kernel: list[int]) -> None:
    """Test the face equation for every odd filling and even parity support."""
    odd = [mask for mask in range(256) if mask.bit_count() % 2 == 1]
    even = [mask for mask in range(256) if mask.bit_count() % 2 == 0]
    require(len(odd) == len(even) == 128, "Incorrect parity classes")
    for f in odd:
        values = [
            reduce(xor, (kernel[t ^ v] for v in NAMES if f & (1 << v)), 0)
            for t in NAMES
        ]
        sums = subset_sums(values)
        require(len(set(sums)) == 256, f"Dependent H entries for f={f:#x}")
        # In eight slots, eight odd multiplicities force a permutation.
        accepted = [mask for mask in even if sums[mask] == 1]
        require(accepted == [0xff], f"Wrong accepted supports for f={f:#x}")
    print(f"Face equation: {len(odd)} odd fillings x {len(even)} even supports;")
    print("  only the full support passes for each filling.")


def check_directions() -> None:
    """Count tables by the common face and the first entry of each row."""
    counts = Counter()
    for common in combinations(NAMES, 4):
        complement = tuple(t for t in NAMES if t not in common)
        first = reduce(xor, common)
        for o, x, y, z in product(common, complement, complement, complement):
            counts[first, o ^ x ^ y ^ z] += 1
    choices = sum(counts.values())
    require(choices == 70 * 4**4, "Incorrect number of reduced choices")
    expected = set(product(NAMES, repeat=2)) - {(0, 0)}
    require(set(counts) == expected, "Directions must be exactly the 63 nonzero pairs")
    # The remaining three entries of each row can be permuted independently.
    tables = choices * factorial(3)**4
    require(tables == 23_224_320, "Incorrect number of table completions")
    print(f"Directions: {len(counts)} nonzero pairs from {choices:,} choices;")
    print(f"  {tables:,} complete tables per odd filling.")


def tensor(v: int, i: int, d: int) -> int:
    """Pack the rows of v (1,i)^T, with the leading one high in each row."""
    word = (1 << d) | i
    return sum(word << (row * (d + 1)) for row in range(LEFT_DIM) if v & (1 << row))


def reduced_bases(n: int, r: int) -> Iterator[tuple[int, ...]]:
    """Yield one reduced row-echelon basis per r-space, low column first."""
    for pivots in combinations(range(n), r):
        rows = []
        for pivot in pivots:
            free = (1 << j for j in range(pivot + 1, n) if j not in pivots)
            rows.append([(1 << pivot) | bits for bits in subset_sums(free)])
        yield from product(*rows)


def subspace_count(n: int, r: int) -> int:
    """Count independent ordered r-tuples and divide by bases per r-space."""
    tuples = prod(2**n - 2**j for j in range(r))
    bases = prod(2**r - 2**j for j in range(r))
    return tuples // bases


def check_space(basis: tuple[int, ...], pairs: dict[int, tuple[int, int]]) -> tuple[set[int], set[int]]:
    """Check the bounds on the union of labels, retaining all left factors."""
    labels, directions = set(), set()
    for matrix in subset_sums(basis):
        if matrix in pairs:
            i, v = pairs[matrix]
            labels.add(i)
            directions.add(v)
    if labels:
        r = len(basis)
        origin = min(labels)
        translated_hull = set(subset_sums(i ^ origin for i in labels))
        affine_dim = len(translated_hull).bit_length() - 1
        if affine_dim > r - 1 or len(labels) > 2**(r - 1):
            raise AssertionError(f"Affine bound failed for basis {basis}")
        if r >= 2 and len(directions) > 1 and len(labels) > 2**(r - 2) + 1:
            raise AssertionError(f"Mixed-direction bound failed for basis {basis}")
        if r >= 3 and len(labels) == 2**(r - 1) and len(directions) != 1:
            raise AssertionError(f"Nonunique extremal direction for basis {basis}")
    return labels, directions


def check_lists(d: int) -> None:
    """Exhaust all ranks and verify the enumeration by Gaussian counts."""
    n = LEFT_DIM * (d + 1)
    pairs = {tensor(v, i, d): (i, v)
             for v in range(1, 1 << LEFT_DIM) for i in range(1, 1 << d)}
    require(len(pairs) == (2**LEFT_DIM - 1) * (2**d - 1), "Tensor collision")
    total = 0
    for r in range(n + 1):
        count = 0
        for basis in reduced_bases(n, r):
            check_space(basis, pairs)
            count += 1
        require(count == subspace_count(n, r), f"Wrong count for d={d}, r={r}")
        total += count
    print(f"List bounds: a={LEFT_DIM}, d={d}, all {total:,} subspaces checked.")

    if d == 3:
        # Right labels 1, 2, 4 are independent. Only a common left factor
        # makes the sum of the three generators readable at label 7.
        for last, expected in ((1, {1, 2, 4, 7}), (2, {1, 2, 4})):
            basis = (tensor(1, 1, d), tensor(1, 2, d), tensor(last, 4, d))
            require(len(set(subset_sums(basis))) == 8, "Example has wrong rank")
            labels, directions = check_space(basis, pairs)
            require(labels == expected and directions == {1, last}, "Example failed")
            print(f"  r=3: left factors {sorted(directions)}, labels {sorted(labels)}.")


def main() -> None:
    """Run the independent finite checks without external data."""
    check_fillings(checked_kernel())
    check_directions()
    for d in (2, 3):
        check_lists(d)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
