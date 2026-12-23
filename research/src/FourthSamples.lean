import FourthConclusion

/-! A single prescribed answer at each point, independent of the future set of observations. With the boundary fixed, polynomially or exponentially many point values are still only a finite set. All zero-location claims pertain to a query model, not ordinary code access. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Collision
open Apex (Point)
open unitInterval
open scoped ContinuousMap ComplexConjugate
variable {S : Set Point} {r : ℤ} {b s : Bool} {ε δ : ℝ}

variable {p q : Point}
def field (r : ℤ) (q p : Point) := bend r (relocate q p)
def view (r : ℤ) (p : Point) := if depth p=0 then bend r (disk p) else 1
theorem field_c (r : ℤ) (g : inside q) : Continuous (field r q) :=
  (bend_c r).comp (relocate_c continuous_const continuous_id (fun _ => g))
theorem field_boundary (r : ℤ) (q : Point) (z : Apex.Ring) :
    field r q (rim z)=z.val^r := by rw [field,fixed,bend_rim]
theorem edge (h : depth p=0) (r : ℤ) (q : Point) : field r q p=view r p := by
  rw [view,ite_eq_left h,field,relocate,h,zero_div,zero_smul,sub_zero,disk]
theorem nonvanishing (p : Point) (k : r≠0) : view r p≠0 := by
  unfold view
  split
  next g =>
    intro a
    have f := (bend_zero k _).mp a
    rw [disk,smul_eq_zero,or_iff_right (inv_ne_zero (positive _).ne')] at f
    simp [depth,f,Apex.gauge] at g
  exact one_ne_zero
theorem at_zero (k : r≠0) (a : inside q) (h : p∈Apex.link b s) :
    field r q p=0 ↔ p=q := (bend_zero k _).trans (unique_zero a h)

def weight (S : Finset Point) (a p : Point) :=
  (depth p/depth a) * ∏ b∈S.erase a, dist p b / dist a b
theorem weight_c (S : Finset Point) (a : Point) : Continuous (weight S a) := by
  have u : Continuous Apex.chart := by unfold Apex.chart;apply Spot.Ordered.Screen.xy_c <;> fun_prop
  have d : Continuous depth := by
    have w : Continuous Apex.gauge := by unfold Apex.gauge;fun_prop
    exact continuous_const.sub (w.comp u)
  exact (d.div_const _).mul (continuous_finsetProd _ (fun i _ =>
    (continuous_id.dist continuous_const).div_const _))
theorem weight_self (S : Finset Point) (u : depth p≠0) : weight S p p=1 := by
  rw [weight,div_self u,one_mul]
  exact Finset.prod_eq_one fun i k => div_self (dist_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp k).1))
theorem weight_other {S : Finset Point} (u : p∈S) (v : p≠q) : weight S q p=0 := by
  rw [weight,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨v,u⟩) (by simp),mul_zero]

def adjust (r : ℤ) (q : Point) (S : Finset Point) (p : Point) :=
  ∑ b∈S, (weight S b p : ℂ)*Complex.log ((field r q b)⁻¹)
def patch (r : ℤ) (q : Point) (S : Finset Point) (p : Point) :=
  field r q p * Complex.exp (adjust r q S p)
theorem patch_c (r : ℤ) (g : inside q) (S : Finset Point) :
    Continuous (patch r q S) := by
  have h : Continuous (adjust r q S) :=
    continuous_finsetSum _ (fun b _ =>
      (Complex.continuous_ofReal.comp (weight_c S b)).mul continuous_const)
  exact (field_c r g).mul (Complex.continuous_exp.comp h)
theorem zero_iff (r : ℤ) (q : Point) (S : Finset Point) (p : Point) :
    patch r q S p=0 ↔ field r q p=0 := by
  rw [patch,mul_eq_zero,or_iff_left (Complex.exp_ne_zero _)]
theorem unchanged (k : depth p=0) (r : ℤ) (q : Point) (S : Finset Point) :
    patch r q S p=field r q p := by
  simp [patch,adjust,weight,k]
theorem pinned (r : ℤ) (q : Point) (S : Finset Point) (z : Apex.Ring) :
    patch r q S (rim z)=z.val^r := by
  have d : depth (rim z)=0 := by rw [depth,rim,Apex.land,(Apex.mark z).2,sub_self]
  rw [unchanged d,field_boundary]
theorem agrees {S : Finset Point} (k : p∈S) (h : field r q p≠0) :
    patch r q S p=view r p := by
  by_cases t : depth p=0
  · rw [unchanged t,edge t]
  have g : adjust r q S p=Complex.log ((field r q p)⁻¹) := by
    rw [adjust,Finset.sum_eq_single_of_mem p k]
    · rw [weight_self _ t,Complex.ofReal_one,one_mul]
    intro i _ u
    rw [weight_other k (Ne.symm u),Complex.ofReal_zero,zero_mul]
  rw [view,ite_eq_right t,patch,g,Complex.exp_log (inv_ne_zero h),mul_inv_cancel₀ h]

end Collision

end
end KnotRoundTrip.Next.Fourth
