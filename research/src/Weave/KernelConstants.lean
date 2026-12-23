import Std

/-!
Concrete certificates for kernel.py, lines 13–30.  Bit i is the coefficient
of X^i; addition of residues is XOR.  Corners are written high bit first.
-/
namespace Weave.KernelConstants

abbrev Corner := Bool × Bool × Bool

def kappa : Corner → BitVec 12
  | (false, false, false) => 129
  | (false, false, true)  => 254
  | (false, true,  false) => 2324
  | (false, true,  true)  => 3354
  | (true,  false, false) => 2831
  | (true,  false, true)  => 1031
  | (true,  true,  false) => 653
  | (true,  true,  true)  => 2549

/-- For a 12-bit residue, `a / 2048` is the carry out of the left shift.
Keep the thirteenth bit until XORing off X^12 + X^6 + X^4 + X + 1. -/
private def timesX (a : Nat) : Nat :=
  (2 * a) ^^^ ((a / 2048) * 0x1053)

private def mulBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => ((b % 2) * a) ^^^ mulBits n (timesX a) (b / 2)

/-- Carryless multiplication modulo 0x1053, consuming all twelve bits of b. -/
def mul (a b : BitVec 12) : BitVec 12 :=
  BitVec.ofNat 12 (mulBits 12 a.toNat b.toNat)

private def powBits : Nat → BitVec 12 → Nat → BitVec 12 → BitVec 12
  | 0, _, _, acc => acc
  | n + 1, x, i, acc =>
    if i = 0 then acc else
      powBits n (mul x x) (i / 2) (if i % 2 = 1 then mul acc x else acc)

/-- Repeated squaring for a twelve-bit exponent (including 4094). -/
def pw (x i : BitVec 12) : BitVec 12 := powBits 12 x i.toNat 1

def zeta : BitVec 12 := 2
def g : BitVec 12 := 937
def gSquare : BitVec 12 := 1198
def numerator : BitVec 12 := 258

theorem g_eq_pw : g = pw zeta 585 := by decide +kernel
theorem gSquare_eq_mul : gSquare = mul g g := by decide +kernel
theorem numerator_eq : numerator = (zeta ^^^ pw zeta 8) := by decide +kernel

/-- Python uses the low, middle and high bits for 1, g and g², respectively.
In corner order the residues are 0, 1, 937, 936, 1198, 1199, 1799, 1798. -/
def label (c : Corner) : BitVec 12 :=
  ((if c.2.2 then 1 else 0) : BitVec 12) ^^^
    (if c.2.1 then g else 0) ^^^ (if c.1 then gSquare else 0)

def denom (c : Corner) : BitVec 12 := zeta ^^^ label c

def invDenom : Corner → BitVec 12
  | (false, false, false) => 2089
  | (false, false, true)  => 4046
  | (false, true,  false) => 3035
  | (false, true,  true)  => 13
  | (true,  false, false) => 883
  | (true,  false, true)  => 538
  | (true,  true,  false) => 3441
  | (true,  true,  true)  => 3263

theorem denom_ne_zero (c : Corner) : denom c ≠ 0 := by
  rcases c with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem mul_invDenom (c : Corner) : mul (denom c) (invDenom c) = 1 := by
  rcases c with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem kappa_eq_fraction (c : Corner) : kappa c = mul numerator (invDenom c) := by
  rcases c with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem kappa_mul_denom (c : Corner) : mul (kappa c) (denom c) = numerator := by
  rcases c with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

/-- The supplied inverses also agree with the particular power in line 30. -/
theorem invDenom_eq_pw (c : Corner) : invDenom c = pw (denom c) 4094 := by
  rcases c with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem kappa_eval (c : Corner) :
    kappa c = mul (zeta ^^^ pw zeta 8) (pw (zeta ^^^ label c) 4094) := by
  rw [kappa_eq_fraction c, numerator_eq, invDenom_eq_pw c, denom]

def sumCorners (f : Corner → BitVec 12) : BitVec 12 :=
  f (false, false, false) ^^^ f (false, false, true) ^^^
  f (false, true,  false) ^^^ f (false, true,  true) ^^^
  f (true,  false, false) ^^^ f (true,  false, true) ^^^
  f (true,  true,  false) ^^^ f (true,  true,  true)

theorem kappa_sum : sumCorners kappa = 1 := by decide +kernel

end Weave.KernelConstants
