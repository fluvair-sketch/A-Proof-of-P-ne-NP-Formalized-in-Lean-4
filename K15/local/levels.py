"""Exact 1,026-coordinate level-two reports. Equality uses all coordinates."""
from functools import lru_cache
from itertools import product
from reader import fast


@lru_cache(maxsize=8192)
def support(n, d):
    """Lucas submasks i of 2R with 1 <= i-R <= n, in reverse order."""
    R = (n + 2) ** d
    m = 2 * R
    i = R + n
    # Round i down to the greatest submask of m not exceeding i.
    bad = i & ~m
    if bad:
        low = (1 << bad.bit_length()) - 1
        i = (i & ~low) | (m & low)
    indices = []
    while i > R:
        indices.append(i - R - 1)
        i = (i - 1) & m
    # Submasks come in pairs i, 2R-i. R itself is not a submask.
    # Initially treat each pair as left/right blank; correct nonblank
    # positions below. The pair count is 2**(popcount(R)-1).
    blank = (1 << 2 | 1 << 4) if R.bit_count() == 1 else 0
    return blank, indices


def parity(w, d):
    mask, positions = support(len(w), d)
    for i in positions:
        mask ^= (1 << int(w[i])) ^ (1 << 4)
    return mask


def descriptor(w):
    # Precondition of the original reader: both 0 and 1 occur.
    assert '0' in w and '1' in w
    return w[0], parity(w, 1), parity(w, 2)


@lru_cache(maxsize=None)
def expand(first, d1, d2):
    out = []
    for d, mask in enumerate((d1, d2), 1):
        out.append(0)
        for seed in product(range(2), repeat=5):
            x = sum(b for i, b in enumerate(seed) if mask >> i & 1) & 1
            for j in range(16):
                # Every non-XOR case in fast uses at most the first symbol.
                out.append(x ^ int(j == 9) if j in (6, 9) else fast(first, d, seed, j))
    assert len(out) == 1026
    return tuple(out)


def report(w):
    return expand(*descriptor(w))
