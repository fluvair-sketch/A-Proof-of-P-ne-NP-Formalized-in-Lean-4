import SquareAngle

/-! Close a positive exchange by the reverse of a negative one.
This order returns both labeled points to their own initial places.
For comparison the reverse of the same exchange has zero winding. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}
open Spot.Ordered.Screen (advance adv_slit adv_unique adv_scale adv_fixed angular rotation xy xy_c slide)
variable {f g s : Bool}

open Spot.Ordered.Screen (adv_stack angular_inj adv_const)

def leg (z : W) (a : TotalAssignment) (d f : Bool) :
    _root_.Path (move z a d true 0) (move z a d true 1) :=
  ⟨⟨move z a d f,move_c z a d f⟩,(same_ends _ _ _ _ _).1,(same_ends _ _ _ _ _).2⟩
def lap (z : W) (a : TotalAssignment) (d f g : Bool) :=
  (leg z a d f).trans (leg z a d g).symm
def exponent (f g : Bool) := B2.step f-B2.step g
def pointer (p : Pair) := ray p.1

theorem backward {X : Type} [TopologicalSpace X] (F : X → ℂ)
    {x y : X} (p : _root_.Path x y) {a : ℂ} (h : advance (F ∘ p) a) :
    advance (F ∘ p.symm) (-a) := by
  obtain ⟨u,c,t,rfl⟩ := h
  refine ⟨fun i => u (unitInterval.symm i),c.comp unitInterval.continuous_symm,fun i => t _,?_⟩
  simp only [unitInterval.symm_one,unitInterval.symm_zero,neg_sub]

theorem cost (z : W) (a : TotalAssignment) (d f g : Bool) (F : Pair → ℂ)
    (h : ∀ b t, F (move z a d b t)=walk b t) :
    advance (F ∘ lap z a d f g) (angular (exponent f g)) := by
  have j (b : Bool) : advance (F ∘ leg z a d b) (angular (B2.step b)) := by
    rw [show F ∘ leg z a d b=walk b from funext (h b)];exact half _
  have k : angular (exponent f g)=angular (B2.step f)+ -angular (B2.step g) := by
    simp only [angular,exponent,Int.cast_sub];ring
  rw [k];exact adv_stack _ _ _ (j f) (backward _ _ (j g))

theorem splice (z : W) (a : TotalAssignment) (d f g : Bool) (t : I) :
    ∃ b v, lap z a d f g t=move z a d b v := by
  rw [lap,_root_.Path.trans_apply]
  split
  · exact ⟨f,_,rfl⟩
  exact ⟨g,_,rfl⟩
theorem running (h : plant z a) (d f g : Bool) (t : I) :
    validAt d z (lap z a d f g t) ∧ separation (lap z a d f g t)≠0 ∧
    pointer (lap z a d f g t)=separation (lap z a d f g t) := by
  obtain ⟨b,v,e⟩ := splice z a d f g t
  rw [e]
  have k := relation z a d b v
  exact ⟨real h d b v,by rw [k.2.1];exact nonzero _ _,k.1.trans k.2.1.symm⟩
theorem full_turn (z : W) (a : TotalAssignment) (d : Bool) :
    advance (separation ∘ lap z a d true false) (angular 2) ∧
    advance (pointer ∘ lap z a d true false) (angular 2) ∧
    advance (separation ∘ lap z a d false true) (angular (-2)) ∧
    advance (separation ∘ lap z a d true true) (angular 0) :=
  ⟨cost _ _ _ true false _ (fun _ _ => (relation _ _ _ _ _).2.1),
    cost _ _ _ true false _ (fun _ _ => (relation _ _ _ _ _).1),
    cost _ _ _ false true _ (fun _ _ => (relation _ _ _ _ _).2.1),
    cost _ _ _ true true _ (fun _ _ => (relation _ _ _ _ _).2.1)⟩

theorem transfer {P Q : I → Pair} {U : Pair → Prop} {e : ℂ} (F : Pair → ℂ)
    (t : Continuous F) (n : ∀ x, U x → F x≠0)
    (s : slide U P Q) (p : advance (F ∘ P) e) : advance (F ∘ Q) e := by
  obtain ⟨H,c,l,r,g,h,k⟩ := s
  let V := F ∘ H
  have b : (fun i => V (0,i))=F ∘ P := by funext i;simp [V,l]
  have a : (fun i => V (1,i))=F ∘ Q := by funext i;simp [V,r]
  rw [←a]
  refine adv_fixed V (t.comp c) (fun x => n _ (k x)) ?_ ?_ (by rw [b];exact p)
  · intro i;simp [V,g]
  intro i;simp [V,h]

theorem classification (z : W) (a : TotalAssignment) (f g : Bool)
    (h : slide (validAt true z) (move z a true f) (move z a true g)) : f=g := by
  have j (b) : advance (pointer ∘ move z a true b) (angular (B2.step b)) := by
    rw [show pointer ∘ move z a true b=walk b from funext fun _ => (relation _ _ _ _ _).1]
    exact half _
  have v := transfer pointer (ray_c.comp continuous_fst)
    (fun _ t => no_center t.1.1) h (j f)
  have e := angular_inj (adv_unique v (j g))
  cases f <;> cases g <;> first | rfl | contradiction

theorem survives (_h : plant z a) (b : Pair) :
    ¬slide (validAt true z) (lap z a true true false) (fun _ => b) := by
  intro s
  have i := transfer pointer (ray_c.comp continuous_fst)
    (fun _ t => no_center t.1.1) s (full_turn _ _ _).2.1
  have t : pointer b≠0 := by
    obtain ⟨_,_,_,e,_,_,p⟩ := s
    exact no_center (z:=z) (by simpa [e] using (p (1,0)).1.1)
  have l : advance (fun _ : I => pointer b) (angular 0) := by
    rw [show angular 0=0 from by simp [angular]];exact adv_const t
  exact (by decide : (2:ℤ)≠0) (angular_inj (adv_unique i l))
end
end KnotRoundTrip.Next.Square
