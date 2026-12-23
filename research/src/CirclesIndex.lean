import CirclesWords
import ScreenOdd
import Mathlib.Topology.Homotopy.Path

/-! Detect a freely specifiable integer vector on the actual
based path homotopy classes of this single fiber, with addition
under concatenation. Path.Homotopic.Quotient is exactly the
underlying path quotient used by Mathlib's FundamentalGroup. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}
open Square (Pair)
open Fold (cross)
open Spot.Ordered.Screen (xy xy_c advance angular adv_scale adv_const adv_slit adv_unique angular_inj)
variable {s r : Label m}

open Spot.Ordered.Screen (adv_stack adv_fixed path_lift)
def origin (m : ℕ) : ↥(focus m) := ⟨basePoint m,point m⟩
abbrev Loop (m : ℕ) := _root_.Path (origin m) (origin m)
abbrev Classes (m : ℕ) := _root_.Path.Homotopic.Quotient (origin m) (origin m)
def measured (s : Label m) (x : ↥(focus m)) := probe s x.val
def recorded (P : Loop m) (s : Label m) (v : ℤ) :=
  advance (measured s ∘ P) (angular (2*v))
theorem c_measured (s : Label m) : Continuous (measured s) :=
  (continuous_probe s).comp continuous_subtype_val
theorem nz (s : Label m) (x : ↥(focus m)) : measured s x≠0 := never s x.2.1

theorem integral_index (P : Loop m) (s : Label m) : ∃! n, recorded P s n := by
  have h := path_lift ((c_measured s).comp P.continuous) (fun _ => nz s _)
  obtain ⟨d,u,c,v,rfl⟩ := h
  have f : Complex.exp (u 1)=Complex.exp (u 0) := by
    rw [v,v,Function.comp_apply,Function.comp_apply,P.source,P.target]
  obtain ⟨n,k⟩ := Complex.exp_eq_one_iff.mp (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp f)
  have l : recorded P s n := by
    refine ⟨u,c,v,?_⟩
    rw [k,angular,Int.cast_mul];push_cast;ring
  refine ⟨n,l,fun a t => ?_⟩
  have compare := angular_inj (adv_unique t l)
  omega

def score (P : Loop m) (s : Label m) := Classical.choose (integral_index P s).exists
theorem computes (P : Loop m) (s : Label m) : recorded P s (score P s) :=
  Classical.choose_spec (integral_index P s).exists

theorem respected {P Q : Loop m} (h : P.Homotopic Q) : score P=score Q := by
  obtain ⟨H⟩ := h
  funext s
  have v : recorded Q s (score P s) := by
    have f : (fun i => measured s (H (0,i)))=measured s ∘ P :=
      funext fun i => congrArg (measured s) (H.map_zero_left i)
    have g : (fun i => measured s (H (1,i)))=measured s ∘ Q :=
      funext fun i => congrArg (measured s) (H.map_one_left i)
    rw [recorded,←g]
    exact adv_fixed (fun x => measured s (H x)) ((c_measured s).comp H.continuous)
      (fun _ => nz s _) (fun i => by rw [H.source,H.source])
      (fun i => by rw [H.target,H.target]) (by rw [f];exact computes P s)
  exact (integral_index Q s).unique v (computes _ _)

def winding (m : ℕ) : Classes m → Vector m :=
  Quotient.lift (s:=_root_.Path.Homotopic.setoid (origin m) (origin m))
    score (fun _ _ h => respected h)

theorem on_path (P : Loop m) :
    winding m (_root_.Path.Homotopic.Quotient.mk P)=score P := rfl
theorem additive (U V : Classes m) : winding m (U.trans V)=winding m U+winding m V := by
  obtain ⟨P,rfl⟩ := _root_.Path.Homotopic.Quotient.mk_surjective U
  obtain ⟨Q,rfl⟩ := _root_.Path.Homotopic.Quotient.mk_surjective V
  rw [←_root_.Path.Homotopic.Quotient.mk_trans,on_path,on_path,on_path]
  funext s
  apply (integral_index (P.trans Q) s).unique (computes _ _)
  have e : angular (2*(score P+score Q) s)=angular (2*score P s)+angular (2*score Q s) := by
    simp only [Pi.add_apply,angular,Int.cast_mul,Int.cast_add];ring
  rw [recorded,e];exact adv_stack (measured s) P Q (computes _ _) (computes _ _)
theorem onto (m : ℕ) : Function.Surjective (winding m) := by
  intro v
  obtain ⟨P,k,a⟩ := all v
  let Q : Loop m := ⟨⟨fun t => ⟨P t,k t⟩,P.continuous.subtype_mk _⟩,
    Subtype.ext P.source,Subtype.ext P.target⟩
  refine ⟨_root_.Path.Homotopic.Quotient.mk Q,?_⟩
  rw [on_path]
  funext s
  exact (integral_index Q s).unique (computes _ _) (a s)
end
end KnotRoundTrip.Next.Overall.Circles
