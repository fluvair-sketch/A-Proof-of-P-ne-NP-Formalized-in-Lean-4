import FourthSharp

/-! A uniform extension, now allowing the discriminant to vanish. Its zero set on the entire surface has at most one point. That point is supported by the positive terminal slot itself, not by a missing slot. -/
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

open Spot.Ordered.Screen (xy xy_re xy_im xy_c)
def centre : Point := (1/3,1/3,0,0,1/3)
def denom (z : ℂ) := ‖z‖+|1-Apex.gauge z|
theorem positive (z : ℂ) : 0<denom z := by
  by_cases t : z=0
  · simp [denom,t,Apex.gauge]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr t) (abs_nonneg _)
def disk (p : Point) := (denom (Apex.chart p))⁻¹ • Apex.chart p
theorem disk_c : Continuous disk := by
  have h : Continuous Apex.chart := by unfold Apex.chart;apply xy_c <;> fun_prop
  have d : Continuous denom := by unfold denom Apex.gauge;fun_prop
  exact ((d.comp h).inv₀ (fun p => (positive _).ne')).smul h
theorem disk_rim (z : Apex.Ring) : disk (rim z)=z.val := by
  rw [disk,rim,Apex.land,denom,(Apex.mark z).2,sub_self,abs_zero,add_zero]
  exact congrArg Subtype.val (Apex.mark_first z)
theorem disk_zero {p : Point} (t : p∈Apex.link b s) :
    disk p=0 ↔ p=centre := by
  have m : disk p=0 ↔ Apex.chart p=0 := by
    rw [disk,smul_eq_zero,or_iff_right (inv_ne_zero (positive _).ne')]
  rw [m]
  constructor
  · rintro g
    rcases p with ⟨a,h,x,y,l⟩
    have L := t.2.1
    have V := t.2.2
    rw [Apex.literal] at V
    simp only [Apex.mass] at L
    rw [Apex.chart,Complex.ext_iff,xy_re,xy_im,Complex.zero_re,Complex.zero_im] at g
    dsimp only at g
    obtain ⟨u,v,_⟩ := V (by linarith)
    simp only [centre,Prod.mk.injEq]
    exact ⟨by linarith,by linarith,u,v,by linarith⟩
  rintro rfl
  rw [Apex.chart,Complex.ext_iff,xy_re,xy_im]
  norm_num [centre]
theorem central (z : W) (s : Bool) :
    centre∈surface z s ↔ sees z s true true false false true := by
  norm_num [centre,surface,Apex.positive,Apex.mass]
theorem represented (x : W) :
    centre∈surface (middle x) true ↔ x∈SAT.language :=
  (central _ _).trans (answer _)

def model (r : ℤ) (p : Point) : ℂ :=
  match r with
  | .ofNat n => disk p ^ n
  | .negSucc n => (conj (disk p))^(n+1)
theorem model_c (r : ℤ) : Continuous (model r) := by
  cases r with
  | ofNat n => exact disk_c.pow n
  | negSucc n => exact (Complex.continuous_conj.comp disk_c).pow (n+1)
theorem model_rim (r : ℤ) (z : Apex.Ring) : model r (rim z)=z.val^r := by
  cases r with
  | ofNat n => simp [model,disk_rim]
  | negSucc n =>
    rw [model,disk_rim,←Complex.inv_eq_conj z.2,zpow_negSucc,inv_pow]
theorem model_zero (k : r≠0) {p : Point} (g : p∈Apex.link b s) :
    model r p=0 ↔ p=centre := by
  rw [←disk_zero g]
  cases r with
  | ofNat n =>
    have a : n≠0 := by intro v;subst n;exact k rfl
    exact ⟨fun h => Classical.byContradiction fun t => pow_ne_zero n t h,
      fun h => by rw [model,h,zero_pow a]⟩
  | negSucc n =>
    simp [model,pow_eq_zero_iff]
def boundary (S : Set Point) (r : ℤ) (f : C(↥S,ℂ)) :=
  ∃ i : ∀ z, rim z∈S, ∀ z : Apex.Ring, f ⟨rim z,i z⟩=z.val^r
theorem some_inside (x : W) (s : Bool) (z : Apex.Ring) : rim z∈surface (middle x) s := by
  rw [shape];exact contained _ _ _
def witness (S : Set Point) (r : ℤ) : C(↥S,ℂ) :=
  ⟨fun p => model r p.val,(model_c r).comp continuous_subtype_val⟩
theorem exact_boundary (x : W) (s : Bool) (r : ℤ) :
    boundary (surface (middle x) s) r (witness _ r) :=
  ⟨some_inside _ _,model_rim _⟩
theorem single (x : W) (k : r≠0) (p : ↥(surface (middle x) s)) :
    witness _ r p=0 ↔ p.val=centre := by
  have t : p.val∈Apex.link (mark x) s := (shape x s).subset p.2
  exact model_zero k t
theorem minimal (x : W) (k : r≠0) :
    (x∈SAT.language ↔
      ∀ f : C(↥(surface (middle x) true),ℂ), boundary _ r f → ∃ p, f p=0) ∧
    (x∈SAT.language ↔
      ∃! p : ↥(surface (middle x) true), witness _ r p=0) := by
  have w := (nonzero x k).2.trans (pin_slot x)
  constructor
  · constructor
    · rintro h f ⟨i,a⟩
      by_contra! no
      exact w.mp ⟨i,f,no,a⟩ h
    intro h
    obtain ⟨p,v⟩ := h _ (exact_boundary x true r)
    exact (represented x).mp (((single x k p).mp v) ▸ p.2)
  constructor
  · intro h
    let p : ↥(surface (middle x) true) := ⟨centre,(represented x).mpr h⟩
    exact ⟨p,(single x k p).mpr rfl,fun q e => Subtype.ext ((single x k q).mp e)⟩
  rintro ⟨p,g,_⟩
  exact (represented x).mp (((single x k p).mp g) ▸ p.2)

end Collision

end
end KnotRoundTrip.Next.Fourth
