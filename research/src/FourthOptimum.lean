import FourthMargin
import FourthCentre

/-! Exact minimax boundary error for every integer winding and every positive clearance δ in the complex discriminant plane. This does not bound running time. -/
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

def radius (b s : Bool) (r : ℤ) (δ : ℝ) :=
  if r=0 ∨ (b=true ∧ s=true) then max 0 (δ-1) else 1+δ
theorem floor (k : fits S r δ ε) : max 0 (δ-1)≤ε := by
  obtain ⟨i,f,h,g⟩ := k
  let z := Apex.path 0
  let p : ↥S := ⟨rim z,i z⟩
  have a : ‖f p-z.val^r‖≤ε := g z
  have m := norm_sub_norm_le (f p) (z.val^r)
  rw [unit] at m
  exact max_le ((norm_nonneg _).trans a) (by linarith [h p])
theorem minimise (d : 0<δ) (k : fits (Apex.link b s) r δ ε) :
    radius b s r δ≤ε := by
  unfold radius; split
  · exact floor k
  next g =>
    have e : r≠0 := fun h => g (.inl h)
    have q : ContractibleSpace ↥(Apex.link b s) :=
      (Apex.classify _ _).mpr fun h => g (.inr h)
    obtain ⟨i,f,n,v⟩ := k
    exact le_of_not_gt fun l => e (vanishing q (preserves i f d n (fun z => (v z).trans_lt l)))

def unitExtension (S : Set Point) (r : ℤ) :=
  ∃ (i : ∀ z, rim z∈S) (f : C(↥S,ℂ)), (∀ p, ‖f p‖=1) ∧
    ∀ z : Apex.Ring, f ⟨rim z,i z⟩=z.val^r
theorem unit_works (h : r=0 ∨ (b=true ∧ s=true)) : unitExtension (Apex.link b s) r := by
  rcases h with rfl|⟨rfl,rfl⟩
  · exact ⟨contained _ _,ContinuousMap.const _ 1,fun _ => norm_one,fun _ => (zpow_zero _).symm⟩
  let f : C(Apex.Strict,ℂ) := ⟨fun p => (direction p).val^r,
    (continuous_subtype_val.comp direction.continuous).zpow₀ r
      (fun p => .inl (Apex.circle_ne _))⟩
  exact ⟨contained _ _,f,fun p => unit _ _,
    fun z => congrArg (fun y : Apex.Ring => y.val^r) (axis z)⟩

theorem radius_on (u : unitExtension S r) (h : max 0 (δ-1)≤ε) :
    fits S r δ ε := by
  obtain ⟨i,f,hf,t⟩ := u
  let m := max 1 δ
  have a : 1≤m := le_max_left _ _
  let g : C(↥S,ℂ) := ⟨fun p => m • f p,(show Continuous (fun _ : ↥S => m) from continuous_const).smul f.continuous⟩
  refine ⟨i,g,fun p => ?_,fun z => ?_⟩
  · change δ≤‖m • f p‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<m),hf,mul_one]
    exact le_max_right _ _
  change ‖m • f _-z.val^r‖≤ε
  rw [t,←show (m-1) • (z.val^r)=m • (z.val^r)-z.val^r by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr a),unit,mul_one]
  have E : m-1=max 0 (δ-1) := by
    unfold m
    rcases le_total 1 δ with l|l
    · rw [max_eq_right l,max_eq_right (sub_nonneg.mpr l)]
    rw [max_eq_left l,max_eq_left (sub_nonpos.mpr l),sub_self]
  exact E.le.trans h

theorem radius_off (i : ∀ z, rim z∈S) (d : 0<δ) (h : 1+δ≤ε) : fits S r δ ε := by
  have g : ‖(δ:ℂ)‖=δ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos d]
  refine ⟨i,ContinuousMap.const _ (δ:ℂ),fun _ => g.ge,fun z => ?_⟩
  exact (norm_sub_le (δ:ℂ) (z.val^r)).trans (by rw [g,unit,add_comm];exact h)
theorem optimum (b s : Bool) (r : ℤ) (d : 0<δ) :
    fits (Apex.link b s) r δ ε ↔ radius b s r δ≤ε := by
  refine ⟨minimise d,fun t => ?_⟩
  unfold radius at t;split at t
  next g => exact radius_on (unit_works g) t
  exact radius_off (contained _ _) d t

theorem exact_bound (x : W) (s : Bool) (r : ℤ) (d : 0<δ) :
    fits (surface (middle x) s) r δ ε ↔
      (if r=0 ∨ (x∉SAT.language ∧ s=true) then max 0 (δ-1) else 1+δ)≤ε := by
  rw [shape,optimum _ _ _ d,radius,mark]
  by_cases g : x∈SAT.language <;> simp [g]
theorem sharp (x : W) (k : r≠0) :
    fits (surface (middle x) true) r 1 ε ↔ (if x∈SAT.language then (2:ℝ) else 0)≤ε := by
  rw [exact_bound _ _ _ zero_lt_one]
  by_cases g : x∈SAT.language <;> norm_num [g,k]

end Collision

end
end KnotRoundTrip.Next.Fourth
