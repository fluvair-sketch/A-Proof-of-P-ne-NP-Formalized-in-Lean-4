import KoszulPrice
import Mathlib.Data.Fintype.BigOperators

/-! Integer linear combinations of observations. Their mass bounds
the total absolute amplification; raw coefficients never need to be
chosen for a particular decomposition. -/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
variable {X Y : Type}

structure Obs (X : Type) where
  fn : (X → ℝ) →ₗ[ℝ] ℝ
  mass : ℕ
  grid : ∀ {s t : ℝ} {v : X → ℝ}, (∀ x, Grid s t (v x)) → Grid s t (fn v)
  bound : ∀ {e : ℝ} {v : X → ℝ}, (∀ x, |v x| ≤ e) → |fn v| ≤ (mass:ℝ)*e

namespace Obs

def point (x : X) : Obs X where
  fn := LinearMap.proj x
  mass := 1
  grid h := h x
  bound h := by simpa using h x

def along (o : Obs X) (f : X → Y) : Obs Y where
  fn := { toFun v := o.fn (fun x => v (f x))
          map_add' := by
            intro v w
            exact map_add o.fn (v ∘ f) (w ∘ f)
          map_smul' := by
            intro c v
            exact map_smul o.fn c (v ∘ f) }
  mass := o.mass
  grid h := o.grid (fun x => h (f x))
  bound h := o.bound (fun x => h (f x))

def diff (o p : Obs X) : Obs X where
  fn := o.fn - p.fn
  mass := o.mass + p.mass
  grid h := (o.grid h).sub (p.grid h)
  bound h := by
    rw [Nat.cast_add,add_mul]
    exact (abs_sub _ _).trans (add_le_add (o.bound h) (p.bound h))

def total {I : Type} [Fintype I] (o : I → Obs X) : Obs X where
  fn := ∑ i, (o i).fn
  mass := ∑ i, (o i).mass
  grid := by
    intro s t v h
    rw [LinearMap.sum_apply]
    have add (A : Finset I) : Grid s t (∑ i ∈ A, (o i).fn v) := by
      induction A using Finset.induction_on with
      | empty => rw [Finset.sum_empty];exact grid_zero _ _
      | @insert i A hi ih => rw [Finset.sum_insert hi];exact ((o i).grid h).add ih
    exact add _
  bound := by
    intro e v h
    rw [LinearMap.sum_apply,Nat.cast_sum,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (o i).bound h)

def sign (c : ℝ) (h : c=1 ∨ c= -1) (o : Obs X) : Obs X where
  fn := c • o.fn
  mass := o.mass
  grid := by
    intro s t v p
    rw [LinearMap.smul_apply,smul_eq_mul]
    rcases h with rfl|rfl
    · rw [one_mul];exact o.grid p
    · rw [neg_one_mul];exact (o.grid p).neg
  bound := by
    intro e v p
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul]
    have a : |c| = 1 := by rcases h with rfl|rfl <;> norm_num
    rw [a,one_mul]
    exact o.bound p

theorem at_point (x : X) (v : X → ℝ) : (point x).fn v = v x := rfl
theorem at_along (o : Obs X) (f : X → Y) (v : Y → ℝ) :
    (o.along f).fn v = o.fn (fun x => v (f x)) := rfl
theorem at_diff (o p : Obs X) (v : X → ℝ) : (o.diff p).fn v = o.fn v - p.fn v := rfl
theorem at_sign (c : ℝ) (h) (o : Obs X) (v : X → ℝ) :
    (sign c h o).fn v = c * o.fn v := rfl
theorem at_total {I : Type} [Fintype I] (o : I → Obs X) (v : X → ℝ) :
    (total o).fn v = ∑ i, (o i).fn v := by
  exact LinearMap.sum_apply _ _ _

theorem scaled (o : Obs X) (v : X → ℝ) (a : ℝ) :
    o.fn (fun x => a * v x) = a * o.fn v := map_smul o.fn a v

theorem scaled_right (o : Obs X) (v : X → ℝ) (a : ℝ) :
    o.fn (fun x => v x * a) = o.fn v * a := by
  simp_rw [mul_comm _ a]
  exact scaled _ _ _

end Obs
end
end VerifierLift.Zeta
