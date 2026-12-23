import OwnCubeRefundPulse

/-! Exactly one more binary place at each squaring. This applies
to the off-diagonal change itself and does not put a diagonal
correction into the recurrence. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {E q : ℕ} {X : Square E}

def AtLevel (X : Square E) (q : ℕ) :=
  ∃ b : ℤ, X=base E (2^q*(2*b+1))

private theorem four (large : 2≤E) : (2:ℤ)^E=4*(2:ℤ)^(E-2) := by
  calc
    _=(2:ℤ)^(2+(E-2)) := by rw [Nat.add_sub_of_le large]
    _=_ := by rw [pow_add];norm_num

theorem first_carry (large : 2≤E) : AtLevel (pulse (off E) 1) 1 := by
  refine ⟨2^(E-2)-1,?_⟩
  rw [pulse,pulse,kick,four large]
  congr 1
  ring

theorem again (large : 2≤E) (step : AtLevel X q) : AtLevel (X*X) (q+1) := by
  obtain ⟨b,rfl⟩ := step
  refine ⟨b+2^(E-2)*2^q*(2*b+1)^2,?_⟩
  rw [square,four large,pow_succ (2:ℤ) q]
  congr 1
  ring

theorem iterate (large : 2≤E) (pos : 1≤q) : AtLevel (pulse (off E) q) q := by
  induction q,pos using Nat.le_induction with
  | base => exact first_carry large
  | succ r _ ih => exact again large ih

theorem exact_digit (step : AtLevel X q) :
    Divisible q (1-X) ∧ ¬Divisible (q+1) (1-X) ∧ Dyadic 0 X := by
  obtain ⟨b,rfl⟩ := step
  have entry (i j : Slot E) :
      (1-base E (2^q*(2*b+1))) i j = (2:ℝ)^q*((-(2*b+1) : ℤ) : ℝ) := by
    simp only [base,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      allOn,Matrix.of_apply,smul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_add,Int.cast_one,Int.cast_ofNat]
    ring
  refine ⟨fun i j => ⟨_,entry i j⟩,?_,?_⟩
  · intro next
    obtain ⟨z,eq⟩ := next (root E) (root E)
    rw [entry,pow_succ (2:ℝ) q,mul_assoc] at eq
    have same := mul_left_cancel₀ (show (2:ℝ)^q≠0 by positivity) eq
    have impossible : -(2*b+1) = 2*z := by exact_mod_cast same
    omega
  intro i j
  refine ⟨(if i=j then 1 else 0)+(2^q*(2*b+1)),?_⟩
  by_cases h : i=j <;>
    simp [base,allOn,h]

theorem carry (large : 2≤E) (pos : 1≤q) :
    Divisible q (1-pulse (off E) q) ∧ ¬Divisible (q+1) (1-pulse (off E) q) ∧
      Dyadic 0 (pulse (off E) q) :=
  exact_digit (iterate large pos)

theorem on_actual {p : Bits} {n : ℕ} (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot E → Input n) (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    (large : 2≤E) (pos : 1≤q) :
    AtLevel (pulse (changeAtEnd s P z f) q) q ∧
    Divisible q (1-pulse (changeAtEnd s P z f) q) ∧
      ¬Divisible (q+1) (1-pulse (changeAtEnd s P z f) q) ∧
      Dyadic 0 (pulse (changeAtEnd s P z f) q) := by
  rw [raw s P z f inj,ite_eq_left sat]
  exact ⟨iterate large pos,carry large pos⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.first_carry
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.again
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.carry
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.on_actual
