import Endpoint
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Span.Defs

/-! # Rational Walsh characters on the binary cube -/

namespace WalshCube
open GateSelf
open scoped Classical

def dot {r : ℕ} (u v : Vec r) : F := ∑ i, u i * v i

def chi {r : ℕ} (u v : Vec r) : ℚ := if dot u v = 0 then 1 else -1

def listens {r : ℕ} (A : Finset (Vec r)) (v : Vec r) : Prop :=
  ∃ u ∈ A, dot u v ≠ 0

theorem zero_char {r : ℕ} (v : Vec r) : chi 0 v = 1 := by
  simp [chi, dot]

theorem chi_mul_self {r : ℕ} (u v : Vec r) : chi u v * chi u v = 1 := by
  by_cases h : dot u v = 0 <;> simp [chi, h]

private theorem bit_cases : ∀ b : F, b = 0 ∨ b = 1 := by decide

private theorem dot_add {r : ℕ} (a u v : Vec r) : dot (a + u) v = dot a v + dot u v := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem chi_add {r : ℕ} (a u v : Vec r) : chi (a + u) v = chi a v * chi u v := by
  unfold chi
  rw [dot_add]
  rcases bit_cases (dot a v) with ha | ha <;>
    rcases bit_cases (dot u v) with hu | hu <;>
      simp [ha, hu, show (1 : F) + 1 = 0 by decide]

/-- A translation that reverses every sign forces the sum to vanish. -/
private theorem sum_flip {G : Type*} [AddGroup G] [Fintype G] (f : G → ℚ) (a : G)
    (flip : ∀ u, f (a + u) = -f u) : (∑ u, f u) = 0 := by
  apply CharZero.neg_eq_self_iff.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun u => (flip u).symm

theorem orth {r : ℕ} (v w : Vec r) :
    ∑ u : Vec r, chi u v * chi u w = if v = w then (Fintype.card (Vec r) : ℚ) else 0 := by
  by_cases h : v = w
  · subst w
    simp [chi_mul_self]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let a : Vec r := Pi.single i 1
  have coord (x : Vec r) : dot a x = x i := by
    simp [dot, a, Pi.single_apply]
  have opposite : chi a v * chi a w = -1 := by
    unfold chi
    rw [coord, coord]
    rcases bit_cases (v i) with hv | hv <;>
      rcases bit_cases (w i) with hw | hw <;> simp [hv, hw] at hi ⊢
  refine sum_flip (fun u => chi u v * chi u w) a ?_
  intro u
  rw [chi_add, chi_add, mul_mul_mul_comm, opposite, neg_one_mul]

/-- The sum over the span vanishes exactly when some generator detects `v`. -/
theorem or_kernel {r : ℕ} (A : Finset (Vec r)) (v : Vec r) :
    (∑ u : Submodule.span F (A : Set (Vec r)), chi (u : Vec r) v) =
      if listens A v then (0 : ℚ) else Fintype.card (Submodule.span F (A : Set (Vec r))) := by
  by_cases h : listens A v
  · rw [ite_eq_left h]
    obtain ⟨a, ha, hav⟩ := h
    let t : Submodule.span F (A : Set (Vec r)) := ⟨a, Submodule.subset_span ha⟩
    refine sum_flip (fun u : Submodule.span F (A : Set (Vec r)) => chi (u : Vec r) v) t ?_
    intro u
    change chi (a + (u : Vec r)) v = -chi (u : Vec r) v
    rw [chi_add, show chi a v = -1 by simp [chi, hav], neg_one_mul]
  rw [ite_eq_right h]
  have hz (u : Submodule.span F (A : Set (Vec r))) : dot (u : Vec r) v = 0 := by
    refine Submodule.span_induction (p := fun x _ => dot x v = 0) ?_ ?_ ?_ ?_ u.property
    · intro x hx
      by_contra hxv
      exact h ⟨x, hx, hxv⟩
    · simp [dot]
    · intro x y _ _ ihx ihy
      rw [dot_add, ihx, ihy, add_zero]
    · intro c x _ ih
      rcases bit_cases c with rfl | rfl
      · simp [dot]
      · rw [one_smul, ih]
  simp [chi, hz]

end WalshCube
