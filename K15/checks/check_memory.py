"""Chapter 8: finite checks of return memory, command order and feedback.

Run with Python 3.10+ (standard library only). The inputs are bits, not SAT
instances. A slot hit means that submitted evidence passed a fixed check;
a miss does not mean that no witness exists. No candidate is generated here.
"""

from collections import Counter
from itertools import product
from typing import NamedTuple

BITS = (0, 1)
Word = tuple[int, ...]


def words(length: int):
    return product(BITS, repeat=length)


# 1. Cut-open ladder. The incoming cut at the left end is -n-1, not -n.
class Sheet(NamedTuple):
    h: dict[tuple[int, int], int]
    r: dict[int, int]

    def star(self, i: int, a: int) -> Word:
        return self.h[i - 1, a], self.r[i], self.h[i, a]

    def flux(self, i: int) -> int:
        return self.h[i, 0] ^ self.h[i, 1]

    def retained(self, d: int) -> Word:
        return tuple(a for a in BITS if self.h[d, a] == self.h[-d - 1, 1 - a])


def open_sheet(q: Word, A: int, B: int) -> Sheet:
    """q[d-1] prescribes the agreeing lane at radius d, not its value."""
    n = len(q)
    x = {0: B}
    for j in range(n + 1):
        v = A if j % 2 == 0 else A ^ B
        x[-j - 1] = v
        if j > 0:
            x[j] = v ^ q[j - 1]
    h = {(i, a): x[i] ^ (a if i >= 0 else 0) for i in x for a in BITS}
    r = {i: x[i - 1] ^ x[i] for i in range(-n, n + 1)}
    return Sheet(h, r)


def J(X: Sheet) -> Sheet:
    """Reflect the cuts and swap lanes; compensate at the central rung."""
    h = {(i, a): X.h[-i - 1, 1 - a] for i, a in X.h}
    r = {i: X.r[-i] ^ int(i == 0) for i in X.r}
    return Sheet(h, r)


def check_ladders() -> None:
    legal = {p: Counter((u, r, v) for u, r, v in words(3) if u ^ r ^ v == p)
             for p in BITS}
    schedules = sites = 0
    for n in range(1, 8):
        for q in words(n):
            schedules += 1
            first = [open_sheet(q, A, B) for A, B in words(2)]
            second = [J(X) for X in first]
            for (A, B), X, Y in zip(words(2), first, second, strict=True):
                assert J(Y) == X and Y.r[0] != X.r[0], (q, A, B)
                for i in range(-n - 1, n + 1):
                    assert X.flux(i) == int(i >= 0) and Y.flux(i) != X.flux(i)
                for d, lane in enumerate(q, start=1):
                    assert X.retained(d) == Y.retained(d) == (lane,), (q, A, B, d)
                    for a in BITS:  # Both directions, exchanging sheet AND lane.
                        assert X.h[d, a] == Y.h[-d - 1, 1 - a]
                        assert Y.h[d, a] == X.h[-d - 1, 1 - a]
                if n > 1:  # A larger cut must not rewrite any old value.
                    old = open_sheet(q[:-1], A, B)
                    for before, after in ((old, X), (J(old), Y)):
                        assert before.h.items() <= after.h.items()
                        assert before.r.items() <= after.r.items()

            # Hold q fixed. Count the four seeds separately at each lifted star.
            for sheet, tables in enumerate((first, second)):
                for i in range(-n, n + 1):
                    for a in BITS:
                        observed = Counter(T.star(i, a) for T in tables)
                        parity = a if i == 0 else 0
                        assert observed == legal[parity], (q, sheet, i, a, observed)
                        sites += 1
    assert schedules == 254
    print(f"Radii 1..7: {schedules} schedules x 4 seeds; {sites} uniform star laws.")
    print("One retained lane per cut on each sheet; both close across sheets; J^2 = 1.")


# 2. Page flags in R,P,S,T order. On an active pair we assume ABAB flips
# the target page and AABB preserves it. We do not test underlying witnesses.
def command(pages: Word, name: str) -> Word:
    r, p, s, t = pages
    if name == "U":
        s ^= int(r == p)
    elif name == "V":
        r ^= int(p == t)
    elif name == "W":
        r ^= int(p == s)
    else:
        raise ValueError(name)
    return r, p, s, t


def run(pages: Word, program: str) -> Word:
    for name in program:  # Chronological order, left to right.
        pages = command(pages, name)
    return pages


def x(pages: Word) -> int:
    return pages[0] ^ pages[1]


def complement(bits: Word) -> Word:
    return tuple(1 - bit for bit in bits)


def check_commands() -> None:
    left, right = "UUVV", "UVUV"
    assert Counter(left) == Counter(right) == Counter(U=2, V=2)
    splits = 0
    for start in words(4):
        r, p, s, t = start
        for name in "UVW":
            end = command(start, name)
            assert command(end, name) == start
            assert command(complement(start), name) == complement(end)
        L, R = run(start, left), run(start, right)
        sigma = p ^ t
        assert L == start and R == (r, p, s ^ (1 ^ sigma), t), start
        assert x(L) == x(R) == x(start)
        u, v = x(command(L, "W")), x(command(R, "W"))
        assert u == x(start) ^ int(p == s)
        assert u ^ v == 1 ^ sigma, start
        splits += int(u != v)
    assert splits == 8

    start = (0, 0, 0, 0)
    L, R = run(start, left), run(start, right)
    assert L == start and R == (0, 0, 1, 0)
    readouts = x(command(L, "W")), x(command(R, "W"))
    assert readouts == (1, 0)
    print(f"UUVV vs UVUV: equal counts, equal x; W separates {splits}/16 starts.")
    print("0000 -> 0000 vs 0010; x = 0 vs 0; after W, x = 1 vs 0.")

    # Optional wiring ONLY: use the post-W x as q(1). Neither model forces
    # this convention, and the chosen lane is not a forced SAT answer.
    for A, B in words(2):
        lanes = [open_sheet((bit,), A, B).retained(1) for bit in readouts]
        assert lanes == [(1,), (0,)]


# 3. Candidate bits are verdicts in CALL order, not indexed by beat.
def eight_beats(start: Word, candidates: Word, k: int = 0) -> tuple[Word, int, Word]:
    """Return working flags, final fixed-slot evidence and actual call times."""
    state = start
    calls = []
    for beat in range(1, 9):
        a, b, c, d = state
        g = b | c | k
        a ^= g                       # First action: flip on a positive read.
        if g == 0:
            k |= candidates[len(calls)]
            calls.append(beat)
        again = b | c | k            # Same b, c and fixed slot, after submission.
        assert g <= again
        a ^= 1 ^ again               # Second action: flip on a negative read.
        state = b, c, d, a
    return state, k, tuple(calls)


def check_feedback() -> None:
    cases = gains = 0
    opportunities = Counter()
    for start in words(4):
        # Independent prediction: with no gain each beat rotates and flips.
        # The eight consecutive windows thus come from this fixed string.
        line = start + complement(start) + start
        times = tuple(t for t in range(1, 9) if line[t] == line[t + 1] == 0)
        opportunities[len(times)] += 1
        for candidates in words(8):
            state, k, calls = eight_beats(start, candidates)
            expected = list(start)
            hit = 0
            for j, t in enumerate(times):
                if candidates[j]:
                    hit = t
                    expected[(t - 1) % 4] ^= 1
                    break
            assert calls == tuple(t for t in times if not hit or t <= hit)
            assert k == int(hit != 0) and state == tuple(expected), (start, candidates)
            cases += 1
            gains += k
            # Separate control: a pre-existing hit cannot be lost or gained anew.
            assert eight_beats(start, candidates, 1) == (start, 1, ())

    assert opportunities == {1: 8, 3: 8}
    # For m opportunities, the first m candidates must all fail to avoid a gain.
    misses = sum(count * 2 ** (8 - m) for m, count in opportunities.items())
    assert (cases, gains, cases - gains) == (4096, 2816, 1280)
    assert cases - gains == misses
    example = eight_beats((0, 0, 0, 1), (0, 1, 0, 0, 0, 0, 0, 0))
    assert example == ((0, 0, 1, 1), 1, (1, 7))
    print(f"Eight beats, k=0: {cases} cases, {gains} increments, {misses} unchanged.")
    print("0001: fail on beat 1, succeed on beat 7 -> 0011. With k=1: no calls.")


# 4. Optional reversible scan on read-only verdicts. A step here is a logical
# update, not the cost of generating or verifying a candidate. The live ledger
# is not reversed: only scratch bits are uncomputed.
def check_scan() -> None:
    cases = 0
    for n in range(1, 9):
        for verdicts in words(n):
            for initial in BITS:
                scratch = [0] * (n + 1)
                steps = 0
                for i in range(n):
                    scratch[i + 1] ^= scratch[i] | verdicts[i]
                    steps += 1
                output = initial ^ scratch[n]
                steps += 1
                for i in reversed(range(n)):
                    scratch[i + 1] ^= scratch[i] | verdicts[i]
                    steps += 1
                assert not any(scratch) and output == initial ^ int(any(verdicts))
                assert steps == 2 * n + 1
                cases += 1
    print(f"Reversible OR scan, N=1..8: {cases} cases, 2N+1 steps, scratch cleared.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require assertions. Run without -O or -OO.")
    check_ladders()
    check_commands()
    check_feedback()
    check_scan()
    print("PASS: finite bit models only; slot evidence is not a SAT decision.")
