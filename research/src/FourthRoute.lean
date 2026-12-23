import FourthMotion
import FourthOptimum

/-! A boundary-fixed homotopy can transport the unique zero along any interior path, for every signed nonzero exponent. A pointwise obligation to meet the discriminant and the identity of its location are distinct. -/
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

def bend (r : ℤ) (z : ℂ) : ℂ :=
  match r with
  | .ofNat n => z^n
  | .negSucc n => (conj z)^(n+1)
theorem bend_c (r : ℤ) : Continuous (bend r) := by
  cases r with
  | ofNat n => exact continuous_id.pow n
  | negSucc n => exact Complex.continuous_conj.pow (n+1)
theorem bend_rim (r : ℤ) (z : Apex.Ring) : bend r z.val=z.val^r := by
  cases r with
  | ofNat n => simp [bend]
  | negSucc n => rw [bend,←Complex.inv_eq_conj z.2,zpow_negSucc,inv_pow]
theorem bend_zero (k : r≠0) (z : ℂ) : bend r z=0 ↔ z=0 := by
  cases r with
  | ofNat n =>
    have a : n≠0 := by intro v;subst n;exact k rfl
    exact ⟨fun h => Classical.byContradiction fun t => pow_ne_zero n t h,
      fun h => by rw [bend,h,zero_pow a]⟩
  | negSucc n => simp [bend,pow_eq_zero_iff]

theorem along (x : W) (k : r≠0) (path : I → Point) (c : Continuous path)
    (g : ∀ t, inside (path t)) :
    ∃ H : C(I × ↥(surface (middle x) true),ℂ),
      (∀ t z, H (t,⟨rim z,some_inside x true z⟩)=z.val^r) ∧
      (∀ t p, H (t,p)=0 ↔ p.val=path t) ∧
      (∀ t, (∃! p, H (t,p)=0) ↔ x∈SAT.language) := by
  let X := ↥(surface (middle x) true)
  let H : C(I × X,ℂ) := ⟨fun v => bend r (relocate (path v.1) v.2.val),
    (bend_c _).comp (relocate_c (c.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) (fun v => g v.1))⟩
  have e (t : I) (p : X) : H (t,p)=0 ↔ p.val=path t := by
    have d : p.val∈Apex.link (mark x) true := (shape _ _).subset p.2
    exact (bend_zero k _).trans (unique_zero (g _) d)
  refine ⟨H,fun t z => ?_,e,fun t => ?_⟩
  · exact (congrArg (bend r) (fixed (path t) z)).trans (bend_rim r z)
  constructor
  · rintro ⟨p,a,_⟩
    exact (within (g t) x).mp (((e t p).mp a) ▸ p.2)
  intro v
  let p : X := ⟨_,(within (g t) x).mpr v⟩
  exact ⟨p,(e _ p).mpr rfl,fun y h => Subtype.ext ((e t y).mp h)⟩

def path (t : I) : Point := (1/3+t.val/6,1/3-t.val/12,0,0,1/3-t.val/12)
theorem path_c : Continuous path := by unfold path;fun_prop
theorem not_fixed (t : I) : inside (path t) := by
  simp only [inside,path,Apex.mass]
  exact ⟨by linarith [t.2.1],by linarith [t.2.2],True.intro,True.intro,by linarith [t.2.2],by ring⟩
theorem moved (x : W) (k : r≠0) :
    ∃ H : C(I × ↥(surface (middle x) true),ℂ),
      (∀ t z, H (t,⟨rim z,some_inside x true z⟩)=z.val^r) ∧
      (∀ t p, H (t,p)=0 ↔ p.val=path t) ∧
      (∀ p, H (0,p)=0 → H (1,p)≠0) := by
  obtain ⟨H,h,g,_⟩ := along x k path path_c not_fixed
  refine ⟨H,h,g,fun p a b => ?_⟩
  have e : path 0=path 1 := ((g 0 p).mp a).symm.trans ((g 1 p).mp b)
  norm_num [path] at e

def forces (z : W) (r : ℤ) :=
  ∀ f : C(↥(surface z true),ℂ), boundary _ r f → ∃ p, f p=0
theorem number (x : W) (k : r≠0) :
    forces (middle x) r ↔ x∈SAT.language := (minimal x k).1.symm
theorem cost (k : r≠0) :
    (∃ B∈P, ∀ x, middle x∈B ↔ forces (middle x) r) ↔ P=NP := by
  constructor
  · rintro ⟨B,h,b⟩
    have d : SAT.language ≤ₚ B := ⟨_,first_fp,fun x => ((b x).trans (number x k)).symm⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (d.mem_P h)
  intro e
  exact ⟨language,hard_slot.mem_P_iff_P_eq_NP.mpr e,fun x => (answer _).trans (number _ k).symm⟩

end Collision

end
end KnotRoundTrip.Next.Fourth
