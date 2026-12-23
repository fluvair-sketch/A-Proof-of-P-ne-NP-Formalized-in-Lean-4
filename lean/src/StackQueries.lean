import StackDensity
import RawBound
import SignedBlocks

/-! Exact decision-tree depth of the full existential stack. Input
bits are independent. No single-witness or single-live-cell promise is used.
The product order is outer choice, column, row, innermost witness. -/
namespace BarrierRoundTrip.Stack
open Signed Raw ProjectedDensity
open Weave.OddCube (Corner Filling parity)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048

abbrev Address (m n : ℕ) := Witness m × Corner × Corner × Witness n
variable {m n : ℕ}

def expand (t : Address m n → Bool) : Tables m n :=
  fun a i j w => t (a,j,i,w)

def raw (m n : ℕ) : (Address m n → Bool) → Bool :=
  stack (anyBit (Witness m)) (stack (allBits Corner) (stack parity (anyBit (Witness n))))

theorem raw_iff {f : Filling} (hf : Weave.OddCube.Odd f) (t : Address m n → Bool) :
    raw m n t = true ↔ accepts f (expand t) := by
  change anyBit _ _ = true ↔ _
  rw [anyBit,decide_eq_true_eq]
  apply exists_congr
  intro a
  rw [LocalNatural.accept_iff hf]
  change allBits _ _ = true ↔ _
  rw [allBits,decide_eq_true_eq]
  apply forall_congr'
  intro j
  have e : (fun i => anyBit (Witness n) (fun w => t (a,j,i,w))) =
      (fun i => project (expand t a) i j) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [project,decide_eq_true_eq,anyBit,decide_eq_true_eq]
    rfl
  exact congrArg (fun g => parity g = true) e |>.to_iff

theorem size (m n : ℕ) : Fintype.card (Address m n) = 2^(m+n+6) := by
  have h : Fintype.card Corner = 8 := by decide
  simp only [Address, Witness, Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,h,Nat.pow_add]
  rw [show (2:ℕ)^6 = 8*8 by decide]
  ac_rfl

/-- Absolute full signed coefficient is 2^(56·2^m), independent of n.
Only nonvanishing is needed for a query lower bound. -/
theorem coefficient (m n : ℕ) :
    mass (raw m n) = (-(2:ℤ)^56)^(2^m) * (-1) := by
  have h : Fintype.card Corner = 8 := by decide
  have bits : Fintype.card (Witness m) = 2^m := by simp [Witness]
  rw [raw,compose,compose,compose,parity_mass,some_mass,some_mass,all_mass,h,bits]
  rfl

theorem nonzero (m n : ℕ) : mass (raw m n) ≠ 0 := by
  rw [coefficient]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (by decide)))) (by decide)

theorem exact_depth {f : Filling} (hf : Weave.OddCube.Odd f) (m n : ℕ) :
    (∀ R : Raw.Tree (Address m n),
      (∀ t, R.run t = true ↔ accepts f (expand t)) → 2^(m+n+6) ≤ R.depth) ∧
    ∃ R : Raw.Tree (Address m n),
      (∀ t, R.run t = true ↔ accepts f (expand t)) ∧ R.depth = 2^(m+n+6) := by
  obtain ⟨lo,R,ok,hi⟩ := Raw.exact_depth (raw m n) (nonzero m n)
  rw [size] at lo hi
  exact ⟨fun T h => lo T fun t => Bool.eq_iff_iff.mpr ((h t).trans (raw_iff hf t).symm),
    R,fun t => by rw [ok,raw_iff hf],hi⟩

end
end BarrierRoundTrip.Stack

#print axioms BarrierRoundTrip.Stack.raw_iff
#print axioms BarrierRoundTrip.Stack.coefficient
#print axioms BarrierRoundTrip.Stack.exact_depth
