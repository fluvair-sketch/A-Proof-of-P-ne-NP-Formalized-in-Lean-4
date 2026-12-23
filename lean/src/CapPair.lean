import CapReflect

/-! Pointwise identical XY movies, both with one full positive
relative turn. With physical collisions forbidden the cap movie
contracts and the original does not. Any cap contraction must lose
projected separation somewhere. -/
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

open Square (Pair)
open Fold (target localAt lap separation value)
open Spot.Ordered.Screen (slide advance angular adv_unique adv_const angular_inj xy xy_c)

def film (z : W) (a b : TotalAssignment) (f g : Bool) : I → Pair :=
  both z ∘ lap z a b false f g
theorem view (z : W) (v : Pair) :
    value z (both z v)=value z v ∧ separation z (both z v)=separation z v := by
  have e (p : Space) {i : ℕ} (h : i≠0) : localAt z (reflect z p) i=localAt z p i :=
    ite_eq_right (by omega : i+N z≠N z)
  simp only [value,separation,both,Square.ray,Square.separation,
    e _ (by decide : 2≠0),e _ (by decide : 1≠0)]
  exact ⟨trivial,trivial⟩
theorem movies (z : W) (a : TotalAssignment) (f g : Bool) (t : I) :
    Square.pointer (Square.lap z a true f g t)=Square.pointer (Square.lap z a false f g t) ∧
    Square.separation (Square.lap z a true f g t)=Square.separation (Square.lap z a false f g t) := by
  simp only [Square.lap,_root_.Path.trans_apply]
  split
  · exact ⟨rfl,(Square.relation _ _ _ _ _).2.1.trans (Square.relation _ _ _ _ _).2.1.symm⟩
  exact ⟨rfl,(Square.relation _ _ _ _ _).2.1.trans (Square.relation _ _ _ _ _).2.1.symm⟩
theorem same_movie (z : W) (a b : TotalAssignment) (f g : Bool) (t : I) :
    value z (lap z a b true f g t)=value z (film z a b f g t) ∧
    separation z (lap z a b true f g t)=separation z (film z a b f g t) := by
  unfold film lap
  simp only [Function.comp_apply,(view _ _).1,(view _ _).2,(Fold.same_angle _ _ _).1,
    (Fold.same_angle _ _ _).2]
  exact movies _ _ _ _ _

theorem angle (z : W) (a b : TotalAssignment) (f g : Bool) :
    advance (separation z ∘ film z a b f g) (angular (Square.exponent f g)) := by
  have t : separation z ∘ lap z a b true f g=separation z ∘ film z a b f g :=
    funext fun i => (same_movie _ _ _ _ _ i).2
  rw [←t];exact (Fold.angle _ _ _ _ _ _).2

theorem c_sep (z : W) : Continuous (separation z) := by
  unfold separation Square.separation localAt
  apply xy_c <;> fun_prop

theorem hits {P : I → Pair} {Q : Pair}
    (r : advance (separation z ∘ P) (angular 2))
    (H : I×I → Pair) (c : Continuous H)
    (s : ∀ t, H (0,t)=P t) (f : ∀ t, H (1,t)=Q)
    (l : ∀ t, H (t,0)=P 0) (u : ∀ t, H (t,1)=P 1) :
    ∃ v, separation z (H v)=0 := by
  by_contra! n
  have a : slide (fun v => separation z v≠0) P (fun _ => Q) := ⟨H,c,s,f,l,u,n⟩
  have k := Square.transfer (separation z) (c_sep _) (fun _ v => v) a r
  have t : separation z Q≠0 := by rw [←f 0];exact n _
  have e : advance (fun _ => separation z Q) (angular 0) := by
    rw [show angular 0=0 from by simp [angular]];exact adv_const t
  exact (by decide : (2:ℤ)≠0) (angular_inj (adv_unique k e))

theorem paired (u : Fold.datum z a) (c : clean z) (h : Square.plant z b) :
    let P := lap z a b true true false
    let Q := film z a b true false
    (∀ t, Fold.pairAt true z (P t) ∧ pairAt z (Q t) ∧
      value z (P t)=value z (Q t) ∧ separation z (P t)=separation z (Q t)) ∧
    P 0=P 1 ∧ Q 0=Q 1 ∧
    advance (separation z ∘ P) (angular 2) ∧ advance (separation z ∘ Q) (angular 2) ∧
    (∀ p, ¬slide (Fold.pairAt true z) P (fun _ => p)) ∧ slide (pairAt z) Q (fun _ => Q 0) :=
  ⟨fun t => ⟨Fold.operates u c h _ _ _ t,carries (Fold.operates u c h _ _ _ t),
    same_movie _ _ _ _ _ t⟩,Fold.closed _ _ _ _ _ _,
    congrArg (both z) (Fold.closed _ _ _ _ _ _),(Fold.angle _ _ _ _ _ _).2,
    angle _ _ _ _ _,Fold.survives _ _ _,transport (Fold.contracts u c h _ _)⟩
end
end KnotRoundTrip.Next.Overall.Cap
