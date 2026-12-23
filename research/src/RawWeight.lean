import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! The unnormalized full-set signed coefficient of a Boolean function. -/
namespace BarrierRoundTrip.Raw
open Finset
noncomputable section
variable {X : Type} [Fintype X]

def weight (t : X → Bool) : ℤ := ∏ x : X, if t x then (-1 : ℤ) else 1

variable [DecidableEq X]

def mass (g : (X → Bool) → Bool) : ℤ :=
  ∑ t : X → Bool, if g t then weight t else 0

def toggle (x : X) (t : X → Bool) : X → Bool :=
  fun y => if y=x then !(t y) else t y

omit [Fintype X] in
theorem toggle_twice (x : X) : Function.Involutive (toggle x) := by
  intro t
  funext y
  by_cases h : y=x <;> simp [toggle,h]

theorem weight_toggle (x : X) (t : X → Bool) : weight (toggle x t) = -weight t := by
  let w (u : X → Bool) (y : X) : ℤ := if u y then -1 else 1
  have same : (∏ y ∈ univ.erase x, w (toggle x t) y) = ∏ y ∈ univ.erase x, w t y := by
    apply prod_congr rfl
    intro y mem
    simp [w,toggle,(mem_erase.mp mem).1]
  have flip : w (toggle x t) x = -w t x := by cases h : t x <;> simp [w,toggle,h]
  change (∏ y, w (toggle x t) y) = -(∏ y, w t y)
  rw [← mul_prod_erase _ (w (toggle x t)) (mem_univ x),
    ← mul_prod_erase _ (w t) (mem_univ x),same,flip,neg_mul]

theorem cancel (x : X) (g : (X → Bool) → Bool) (h : ∀ t, g (toggle x t) = g t) :
    mass g = 0 := by
  let e : (X → Bool) ≃ (X → Bool) := ⟨toggle x,toggle x,toggle_twice x,toggle_twice x⟩
  let W (t : X → Bool) := if g t then weight t else 0
  have neg (t) : W (e t) = -W t := by
    change (if g (toggle x t) then weight (toggle x t) else 0) = -W t
    rw [h,weight_toggle]
    cases v : g t <;> simp [W,v]
  have eq := e.sum_comp W
  simp_rw [neg,Finset.sum_neg_distrib] at eq
  change (∑ t, W t) = 0
  omega

theorem sum_weight (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    (∑ t : X → Bool, weight t) = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa only [mass,ite_true] using cancel x (fun _ => true) (fun _ => rfl)

end
end BarrierRoundTrip.Raw

#print axioms BarrierRoundTrip.Raw.weight_toggle
#print axioms BarrierRoundTrip.Raw.cancel
#print axioms BarrierRoundTrip.Raw.sum_weight
