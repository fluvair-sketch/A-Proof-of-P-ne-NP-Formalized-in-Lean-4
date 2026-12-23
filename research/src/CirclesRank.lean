import CirclesIndex
import Mathlib.Data.ZMod.Basic

/-! A lower bound for any list generating the based homotopy
classes by concatenation and reversal. Reduce the independent
integer winding coordinates modulo two only for this count. -/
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

open _root_.Path.Homotopic.Quotient (mk mk_symm mk_surjective)
theorem reversal (P : Classes m) : winding m P.symm = -winding m P := by
  obtain ⟨p,rfl⟩ := mk_surjective P
  rw [←mk_symm,on_path,on_path]
  funext s
  apply (integral_index p.symm s).unique (computes _ _)
  have q : angular (2*(-score p) s) = -angular (2*score p s) := by
    simp only [Pi.neg_apply,angular,Int.cast_mul,Int.cast_neg];ring
  rw [recorded,q];exact Square.backward (measured s) p (computes _ _)

theorem constant (m : ℕ) :
    winding m (_root_.Path.Homotopic.Quotient.refl (origin m))=0 := by
  let P : Loop m := _root_.Path.refl _
  change score P=0
  funext s
  apply (integral_index P s).unique (computes _ _)
  rw [recorded,show angular (2*(0:Vector m) s)=0 from by simp [angular]]
  exact adv_const (nz s _)

inductive Generates (f : Fin n → Classes m) : Classes m → Prop where
  | start : Generates f (_root_.Path.Homotopic.Quotient.refl (origin m))
  | one (i : Fin n) : Generates f (f i)
  | back {P : Classes m} : Generates f P → Generates f P.symm
  | join {P Q : Classes m} : Generates f P → Generates f Q → Generates f (P.trans Q)

abbrev Mask (m : ℕ) := Label m → ZMod 2
def parity (P : Classes m) : Mask m := fun s => (winding m P s : ZMod 2)
def linear (f : Fin n → Classes m) (v : Fin n → ZMod 2) : Mask m :=
  fun s => ∑ i, v i * parity (f i) s

theorem emitted {f : Fin n → Classes m} {P : Classes m} (h : Generates f P) :
    ∃ v, linear f v=parity P := by
  induction h with
  | start => exact ⟨0,by funext s;simp [linear,parity,constant]⟩
  | one i =>
    refine ⟨fun j => if j=i then 1 else 0,?_⟩
    funext s;simp [linear]
  | @back P _ ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨-v,?_⟩
    funext s
    change (∑ j, (-v) j * parity (f j) s)=(winding m P.symm s : ZMod 2)
    rw [reversal,Pi.neg_apply,Int.cast_neg,←show linear f v s=(winding m P s : ZMod 2) from congrFun h s]
    simp [linear]
  | @join P Q _ _ a b =>
    obtain ⟨u,r⟩ := a
    obtain ⟨v,t⟩ := b
    refine ⟨u+v,?_⟩
    funext s
    change (∑ j, (u+v) j * parity (f j) s)=(winding m (P.trans Q) s : ZMod 2)
    rw [additive,Pi.add_apply,Int.cast_add,
      ←show linear f u s=(winding m P s : ZMod 2) from congrFun r s,
      ←show linear f v s=(winding m Q s : ZMod 2) from congrFun t s]
    simp [linear,add_mul,Finset.sum_add_distrib]

theorem lower (f : Fin n → Classes m) (h : ∀ p, Generates f p) : 2^m ≤ n := by
  have r : Function.Surjective (linear f) := by
    intro a
    obtain ⟨P,q⟩ := onto m (fun i => ((a i).val:ℤ))
    obtain ⟨v,t⟩ := emitted (h P)
    refine ⟨v,t.trans ?_⟩
    funext i
    simp [parity,q]
  have l := Fintype.card_le_of_surjective _ r
  simp only [Mask,Label,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card] at l
  exact (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp l
end
end KnotRoundTrip.Next.Overall.Circles
