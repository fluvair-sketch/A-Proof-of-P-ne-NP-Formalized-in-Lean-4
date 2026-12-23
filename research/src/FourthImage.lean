import FourthBoundary

/-! The set of all integer windings readable on the fixed rim is intrinsic to the marked inclusion. No particular generator, sign, degree or polynomial-time program is assumed. Contractible domains permit only zero. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Apex (Point)
open Spot.Ordered.Screen (advance angular angular_inj adv_unique adv_const adv_fixed adv_scale)
open unitInterval
open scoped ContinuousMap
variable {S : Set Point} {r : ℤ}
def windings (S : Set Point) : Set ℤ :=
  {d | ∃ (inside : ∀ z, rim z∈S) (f : C(↥S,ℂ)), (∀ p, f p≠0) ∧
    advance (fun t => f ⟨rim (Apex.path t),inside _⟩) (angular (2*d))}
theorem included (t : extendsOver S r) : r∈windings S := by
  obtain ⟨i,f,n,w⟩ := t
  refine ⟨i,f,n,?_⟩
  simp only [w];exact advance_power _
theorem vanishing (c : ContractibleSpace ↥S) (g : r∈windings S) : r=0 := by
  obtain ⟨i,f,n,w⟩ := g
  obtain ⟨p,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp c
  let u (t : I) : ↥S := ⟨rim (Apex.path t),i _⟩
  have h : Continuous u := (rim_c.comp Apex.path_c).subtype_mk _
  let Q (v : I×I) := f (H (v.1,u v.2))
  have t : Continuous Q := f.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (h.comp continuous_snd)))
  let F := fun v : I×I => (Q (v.1,0))⁻¹*Q v
  have k : Continuous F :=
    ((t.comp (continuous_fst.prodMk continuous_const)).inv₀ (fun _ => n _)).mul t
  have a (t : I) : F (t,0)=1 := inv_mul_cancel₀ (n _)
  have b (t : I) : F (t,1)=1 := by
    have j : u 1=u 0 := Subtype.ext (congrArg rim Apex.lap.symm)
    change (Q (t,0))⁻¹*f (H (t,u 1))=1
    rw [j];exact a _
  have v : advance (fun t => Q (0,t)) (angular (2*r)) := by
    have e : (fun t => Q (0,t))=(fun t => f (u t)) :=
      funext fun t => congrArg f (H.map_zero_left (u t))
    rw [e];exact w
  have y := adv_fixed F k (fun _ => mul_ne_zero (inv_ne_zero (n _)) (n _))
    (fun t => (a t).trans (a _).symm) (fun t => (b t).trans (b _).symm)
    ((adv_scale (inv_ne_zero (n (H (0,u 0))))).mp v)
  have e : (fun t => F (1,t))=(fun _ => (1:ℂ)) := by
    funext t
    have q (j) : Q (1,j)=f p := congrArg f (H.map_one_left _)
    change (Q (1,0))⁻¹*Q (1,t)=1
    rw [q,q,inv_mul_cancel₀ (n p)]
  rw [e] at y
  have z : advance (fun _ => (1:ℂ)) (angular 0) := by
    rw [show angular 0=0 from by simp [angular]];exact adv_const one_ne_zero
  have g := angular_inj (adv_unique y z)
  omega

theorem range (x : W) (s : Bool) (d : ℤ) :
    d∈windings (surface (middle x) s) ↔ d=0 ∨ (x∉SAT.language ∧ s=true) := by
  rw [shape]
  constructor
  · intro h
    by_cases k : mark x=true ∧ s=true
    · exact .inr ⟨of_decide_eq_true k.1,k.2⟩
    exact .inl (vanishing ((Apex.classify _ _).mpr k) h)
  intro k
  apply included
  rwa [classification,mark,decide_eq_true_eq]

theorem image_group (x : W) (s : Bool) :
    windings (surface (middle x) s)=
      (if x∉SAT.language ∧ s=true then Set.univ else ({0} : Set ℤ)) := by
  ext i
  rw [range]
  split_ifs with h <;> simp [h]

end
end KnotRoundTrip.Next.Fourth
