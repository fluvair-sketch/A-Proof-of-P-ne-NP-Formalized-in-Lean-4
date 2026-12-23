import ApexBody

/-! Radial homeomorphism between a plane triangular rim and the
ordinary unit circle. There is no overcrossing convention here. -/
namespace KnotRoundTrip.Next.Shore.Apex
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {m s t h x y l : Bool} {a : TotalAssignment}

open unitInterval
open scoped ContinuousMap

open Spot.Ordered.Screen (xy xy_re xy_im)
def gauge (z : ℂ) := max (-z.re) (max (-z.im) (z.re+z.im))
abbrev Rim := {z : ℂ // gauge z=1}
abbrev Ring := {z : ℂ // ‖z‖=1}
theorem measured (z : ℂ) :
    gauge z=1 ↔ -z.re≤1 ∧ -z.im≤1 ∧ z.re+z.im≤1 ∧
      (-z.re=1 ∨ -z.im=1 ∨ z.re+z.im=1) := by
  unfold gauge
  rcases le_total (-z.im) (z.re+z.im) with a|a
  · rw [max_eq_right a]
    rcases le_total (-z.re) (z.re+z.im) with h|h
    · rw [max_eq_right h];grind
    rw [max_eq_left h];grind
  rw [max_eq_left a]
  rcases le_total (-z.re) (-z.im) with h|h
  · rw [max_eq_right h];grind
  rw [max_eq_left h];grind

theorem gauge_pos {z : ℂ} (h : z≠0) : 0<gauge z := by
  by_contra! k
  rw [gauge,max_le_iff,max_le_iff] at k
  apply h
  rw [Complex.ext_iff,Complex.zero_re,Complex.zero_im]
  constructor <;> linarith [k.1,k.2.1,k.2.2]
theorem gauge_hom (z : ℂ) {r : ℝ} (h : 0<r) :
    gauge (r • z)=r*gauge z := by
  simp [gauge]
  rw [mul_max_of_nonneg _ _ h.le,mul_max_of_nonneg _ _ h.le,mul_neg,mul_neg,mul_add]

theorem rim_ne (z : Rim) : z.val≠0 := by
  intro h
  have k := z.2
  simp [h,gauge] at k
theorem circle_ne (z : Ring) : z.val≠0 :=
  norm_ne_zero_iff.mp (by rw [z.2];exact one_ne_zero)

def cast (z : Rim) : Ring :=
  ⟨‖z.val‖⁻¹ • z.val,by
    have p := norm_pos_iff.mpr (rim_ne z)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']⟩
def mark (z : Ring) : Rim :=
  ⟨(gauge z.val)⁻¹ • z.val,by
    have p := gauge_pos (circle_ne z)
    rw [gauge_hom _ (inv_pos.mpr p),inv_mul_cancel₀ p.ne']⟩

theorem cast_first (z : Rim) : mark (cast z)=z := by
  have p := norm_pos_iff.mpr (rim_ne z)
  apply Subtype.ext
  change (gauge (‖z.val‖⁻¹ • z.val))⁻¹ • ‖z.val‖⁻¹ • z.val=z.val
  rw [gauge_hom _ (inv_pos.mpr p),z.2,mul_one,inv_inv,smul_smul,
    mul_inv_cancel₀ p.ne',one_smul]
theorem mark_first (z : Ring) : cast (mark z)=z := by
  have p := gauge_pos (circle_ne z)
  apply Subtype.ext
  change ‖(gauge z.val)⁻¹ • z.val‖⁻¹ • (gauge z.val)⁻¹ • z.val=z.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),z.2,mul_one,
    inv_inv,smul_smul,mul_inv_cancel₀ p.ne',one_smul]

def radial : Rim ≃ₜ Ring where
  toFun := cast
  invFun := mark
  left_inv := cast_first
  right_inv := mark_first
  continuous_toFun := by
    have g : Continuous (fun z : Rim => ‖z.val‖) := continuous_subtype_val.norm
    exact ((g.inv₀ (fun z => norm_ne_zero_iff.mpr (rim_ne z))).smul
      continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have g : Continuous (fun z : Ring => gauge z.val) := by unfold gauge;fun_prop
    exact ((g.inv₀ (fun z => (gauge_pos (circle_ne z)).ne')).smul
      continuous_subtype_val).subtype_mk _

end
end KnotRoundTrip.Next.Shore.Apex
