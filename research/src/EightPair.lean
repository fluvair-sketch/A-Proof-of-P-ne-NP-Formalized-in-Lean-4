import OrthCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Two eight-slot programs that read each other's orthogonal targets

Slots are numbered from zero. Block I occupies slots 0–3 and block J slots
4–7. Each product uses only primary inputs and earlier slots of its own block.
The word swap in the target does not move either block of mask bits.
-/
namespace EightPair
open GateSelf OrthCore ProgramGraph

/-- The real block: copy, two zero products, and the product of the two bits. -/
def R (w : Word) : Vec 4 :=
  ![1 * w 0, 0 * 0, 0 * 0, w 0 * w 1]

/-- The shadow block. The third product uses the second; the fourth uses the first. -/
def S (b : Vec 4) (w : Word) : Vec 4 :=
  let s₁ := b 2 * w 0
  let s₂ := b 3 * w 1
  let s₃ := (b 0 + s₂) * w 0
  let s₄ := (b 1 + s₁) * w 1
  ![s₁, s₂, s₃, s₄]

/-- Every monomial in the masked shadow trace occurs twice. -/
theorem shadow_zero (b : Vec 4) (w : Word) : (∑ j, b j * S b w j) = 0 := by
  rw [Fin.sum_univ_four]
  change b 0 * (b 2 * w 0) + b 1 * (b 3 * w 1) +
    b 2 * ((b 0 + b 3 * w 1) * w 0) + b 3 * ((b 1 + b 2 * w 0) * w 1) = 0
  calc
    _ = (2 : F) * (b 0 * b 2 * w 0 + b 1 * b 3 * w 1 + b 2 * b 3 * w 0 * w 1) := by ring
    _ = 0 := by rw [show (2 : F) = 0 by decide, zero_mul]

/-- The third shadow slot alone reads the entire masked real trace. -/
theorem shadow_third (b : Vec 4) (w : Word) : S b w 2 = ∑ j, b j * R w j := by
  rw [Fin.sum_univ_four]
  change (b 0 + b 3 * w 1) * w 0 =
    b 0 * (1 * w 0) + b 1 * (0 * 0) + b 2 * (0 * 0) + b 3 * (w 0 * w 1)
  ring

def blockI (a : Vec 8) : Vec 4 := ![a 0, a 1, a 2, a 3]
def blockJ (a : Vec 8) : Vec 4 := ![a 4, a 5, a 6, a 7]

def blocks (l r : Vec 4) : Vec 8 :=
  ![l 0, l 1, l 2, l 3, r 0, r 1, r 2, r 3]

/-- Real I, shadow J. Read slots 3 and 6. -/
def A : Prog 8 where
  trace u := blocks (R u.1) (S (blockJ u.2.2) u.2.1)
  low := 0
  alpha := ![0, 0, 0, 1, 0, 0, 1, 0]

/-- Shadow I, real J. Read slots 2 and 7. -/
def B : Prog 8 where
  trace u := blocks (S (blockI u.2.2) u.2.1) (R u.1)
  low := 0
  alpha := ![0, 0, 1, 0, 0, 0, 0, 1]

private theorem sum_blocks (a : Vec 8) (l r : Vec 4) :
    (∑ j, a j * blocks l r j) =
      (∑ j, blockI a j * l j) + (∑ j, blockJ a j * r j) := by
  rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  have regroup (t p q v z : F) : t + p + q + v + z = t + (p + q + v + z) := by
    simp only [add_assoc]
  exact regroup (a 0 * l 0 + a 1 * l 1 + a 2 * l 2 + a 3 * l 3)
    (a 4 * r 0) (a 5 * r 1) (a 6 * r 2) (a 7 * r 3)

private theorem readout_zero (g : Addr 8 → Vec 8) (b : Vec 8) (u : Addr 8) :
    readout g 0 b u = ∑ j, b j * g u j := by
  simp [readout, Wire.eval]

private theorem real_plus_shadow (x y : Word) (b : Vec 4) :
    base x + S b y 2 = base x + b 0 * y 0 + b 3 * base y := by
  change base x + (b 0 + b 3 * y 1) * y 0 = base x + b 0 * y 0 + b 3 * (y 0 * y 1)
  ring

def P (u : Addr 8) : F := base u.1 + u.2.2 4 * u.2.1 0 + u.2.2 7 * base u.2.1
def Q (u : Addr 8) : F := base u.1 + u.2.2 0 * u.2.1 0 + u.2.2 3 * base u.2.1

theorem out_A (u : Addr 8) : (label A).out u = P u := by
  calc
    _ = ∑ j, A.alpha j * A.trace u j := readout_zero A.trace A.alpha u
    _ = A.trace u 3 + A.trace u 6 := by
      rw [Fin.sum_univ_eight]
      let g := A.trace u
      change 0 * g 0 + 0 * g 1 + 0 * g 2 + 1 * g 3 +
        0 * g 4 + 0 * g 5 + 1 * g 6 + 0 * g 7 = g 3 + g 6
      simp only [zero_mul, one_mul, zero_add, add_zero]
    _ = P u := real_plus_shadow u.1 u.2.1 (blockJ u.2.2)

theorem out_B (u : Addr 8) : (label B).out u = Q u := by
  calc
    _ = ∑ j, B.alpha j * B.trace u j := readout_zero B.trace B.alpha u
    _ = B.trace u 2 + B.trace u 7 := by
      rw [Fin.sum_univ_eight]
      let g := B.trace u
      change 0 * g 0 + 0 * g 1 + 1 * g 2 + 0 * g 3 +
        0 * g 4 + 0 * g 5 + 0 * g 6 + 1 * g 7 = g 2 + g 7
      simp only [zero_mul, one_mul, zero_add, add_zero]
    _ = B.trace u 7 + B.trace u 2 := add_comm _ _
    _ = Q u := real_plus_shadow u.1 u.2.1 (blockI u.2.2)

theorem target_A (u : Addr 8) : (label A).target u = Q u := by
  change base u.1 + (∑ j, u.2.2 j * blocks (R u.2.1) (S (blockJ u.2.2) u.1) j) = Q u
  rw [sum_blocks, shadow_zero, add_zero, ← shadow_third]
  exact real_plus_shadow u.1 u.2.1 (blockI u.2.2)

theorem target_B (u : Addr 8) : (label B).target u = P u := by
  change base u.1 + (∑ j, u.2.2 j * blocks (S (blockI u.2.2) u.1) (R u.2.1) j) = P u
  rw [sum_blocks, shadow_zero, zero_add, ← shadow_third]
  exact real_plus_shadow u.1 u.2.1 (blockJ u.2.2)

/-- Selecting only the first bit of mask J separates the two functions. -/
theorem P_ne_Q : P ≠ Q := by
  intro h
  have e := congrFun h (![0, 0], ![1, 0], ![0, 0, 0, 0, 1, 0, 0, 0])
  revert e
  decide

/-- The two actual readouts exchange the two targets on the full address space. -/
theorem pair : Mutual (label A) (label B) := by
  constructor
  · change (label B).out = (label A).target
    funext u
    rw [out_B, target_A]
  · change (label A).out = (label B).target
    funext u
    rw [out_A, target_B]

end EightPair
