import CapFiber

/-! Noncontractibility itself, with no endpoint conditions on
the proposed contraction. Normalize a freely moving base point
along the homotopy before applying logarithmic invariance. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

open Spot.Ordered.Screen (advance angular angular_inj adv_unique adv_const adv_fixed adv_scale)

theorem free_base (H : I×I → ℂ) (c : Continuous H)
    (n : ∀ x, H x≠0) (l : ∀ t, H (t,0)=H (t,1))
    (s : advance (fun t => H (0,t)) (angular 2))
    (f : ∀ t, H (1,t)=H (1,0)) : False := by
  let F : I×I → ℂ := fun p => (H (p.1,0))⁻¹*H p
  have k : Continuous F :=
    ((c.comp (continuous_fst.prodMk continuous_const)).inv₀ (fun _ => n _)).mul c
  have a (t : I) : F (t,0)=1 := inv_mul_cancel₀ (n _)
  have b (t : I) : F (t,1)=1 := by
    change (H (t,0))⁻¹*H (t,1)=_
    rw [←l];exact a _
  have x := adv_fixed F k (fun p => mul_ne_zero (inv_ne_zero (n _)) (n _))
    (fun t => (a t).trans (a _).symm) (fun t => (b t).trans (b _).symm)
    ((adv_scale (inv_ne_zero (n (0,0)))).mp s)
  have z : (fun t => F (1,t))=(fun _ => (1:ℂ)) := by
    funext t
    change (H (1,0))⁻¹*H (1,t)=_
    rw [f t];exact a 1
  rw [z] at x
  have r : advance (fun _ => (1:ℂ)) (angular 0) := by
    rw [show angular 0=0 from by simp [angular]];exact adv_const one_ne_zero
  exact (by decide : (2:ℤ)≠0) (angular_inj (adv_unique x r))

theorem obstruction (h : Fold.winding z q) (l : Fold.fiber true z q⊆A)
    (u : A⊆cube (Expand.form true z)) : ¬ContractibleSpace ↥A := by
  intro j
  obtain ⟨f,c,p,k,t⟩ := h
  obtain ⟨a,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp j
  let v : I → ↥A := fun r => ⟨f r,l (p r)⟩
  have w : Continuous v := c.subtype_mk _
  let L : I×I → ℂ := fun r => Square.ray (Fold.localAt z (H (r.1,v r.2)).val)
  have m : Continuous L := Square.ray_c.comp ((Fold.c_local z).comp
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (w.comp continuous_snd)))))
  refine free_base L m (fun r => Fold.absent (u (H _).2)) ?_ ?_ ?_
  · intro r
    have e : v 0=v 1 := Subtype.ext k
    change Square.ray (Fold.localAt z (H (r,v 0)).val) =
      Square.ray (Fold.localAt z (H (r,v 1)).val)
    rw [e]
  · have e : (fun t => L (0,t))=(fun t => Square.ray (Fold.localAt z (f t))) := by
      funext t
      exact congrArg (fun p : ↥A => Square.ray (Fold.localAt z p.val)) (H.map_zero_left (v t))
    rwa [e]
  intro r
  have eq (i : I) : L (1,i)=Square.ray (Fold.localAt z a.val) :=
    congrArg (fun p : ↥A => Square.ray (Fold.localAt z p.val)) (H.map_one_left (v i))
  exact (eq r).trans (eq _).symm

theorem nontrivial (h : Fold.winding z q) :
    ¬ContractibleSpace ↥(Fold.fiber true z q) ∧
    ¬ContractibleSpace ↥(cube (Expand.form true z)) :=
  ⟨obstruction h (Set.Subset.refl _) (fun _ t => t.1),
   obstruction h (fun _ t => t.1) (Set.Subset.refl _)⟩
end
end KnotRoundTrip.Next.Overall.Cap
