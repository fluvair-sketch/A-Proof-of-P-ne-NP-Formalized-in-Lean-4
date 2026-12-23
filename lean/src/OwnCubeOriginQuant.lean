import OwnCubeOriginAligned

/-! The exact exchange of quantifiers on the very same FP
answers. If the tested pair is announced first, one bit is
necessary and sufficient. Before the pair is known, exactly
n bits are necessary and sufficient. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Pairs (Input)
namespace Query
variable {p : Bits} {T : Finset Bits} {n : ℕ} {F : Bits → Bits}
    (P : Pairs p n) (x : Input n) (i : Fin n)

theorem canonical (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (use : Implicit.ForEach F) :
    result P x i (pick F)=F (pair p (P.row i (!(x i)))) := by
  have first := P.required i false
  have second := P.required i true
  have fa := use p _ ((mandatory_iff valid no).mp (member.mp first))
  have fb := use p _ ((mandatory_iff valid no).mp (member.mp second))
  rw [result,ask,printed F (P.typed x) fa.2.1 fb.2.1]
  cases bit : x i
  · have seen := P.atRow x i
    rw [bit] at seen
    exact ite_eq_right (fun ok => (fa.2.2 _ fa.2.1).mpr rfl (ok.2 _ seen))
  have away := P.missing x i
  simp only [bit,Bool.not_true] at away
  exact ite_eq_left ⟨fa.1,fun r m => (fa.pass valid r).mpr (fun eq => away (eq ▸ m))⟩

def OneAtATime (P : Pairs p n) (H : Bits → Bits) (b : ℕ) :=
  ∀ i, ∃ message : Input n → Fin b → Bool, ∃ answer : (Fin b → Bool) → Bits,
    ∀ x, answer (message x)=result P x i H

def Joint (P : Pairs p n) (H : Bits → Bits) (b : ℕ) :=
  ∃ message : Input n → Fin b → Bool, ∃ answer : (Fin b → Bool) → Fin n → Bits,
    ∀ x i, answer (message x) i=result P x i H

theorem order (valid : p∈Shore.dom) (core : Core p T) (use : Implicit.ForEach F) (pos : 0<n)
    (b : ℕ) :
    (OneAtATime P (pick F) b ↔ 1≤b) ∧ (Joint P (pick F) b ↔ n≤b) := by
  have no := Drop.negative core
  have program := gives use
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro works
    let i : Fin n := ⟨0,pos⟩
    obtain ⟨message,answer,ok⟩ := works i
    by_contra! zero
    have eq : message (fun _ => false)=message (fun _ => true) := by funext j;exact False.elim (zero.not_ge (Nat.zero_le j.val |>.trans_lt j.isLt))
    have out := (ok (fun _ => false)).symm.trans ((congrArg answer eq).trans (ok (fun _ => true)))
    exact Bool.false_ne_true (different P _ _ i i valid no program out).2
  · intro room i
    let j : Fin b := ⟨0,room⟩
    exact ⟨fun v _ => v i,fun m => F (pair p (P.row i (!(m j)))),
      fun x => (canonical P x i valid no use).symm⟩
  rw [←P.bits_iff core]
  exact exists_congr fun view => (exact_signal P valid core program view).trans
    (P.only_index core view).symm

theorem one_probe (valid : p∈Shore.dom) (no : p∉Shore.Q) (use : Implicit.ForEach F)
    (x : Input n) (i : Fin n) :
    let a := P.row i false
    let b := P.row i true
    let j := Implicit.pivot a b
    j<Shore.width p ∧
    result P x i (pick F)=Implicit.bitPick F p a b (P.row i (x i)) := by
  have ne : P.row i false≠P.row i true := fun e => Bool.false_ne_true (P.different _ _ _ _ e).2
  obtain ⟨le,sep⟩ := Implicit.coordinate (P.required i false) (P.required i true) ne
  refine ⟨le,?_⟩
  rw [canonical P x i valid no use]
  cases h : x i <;> simp [Implicit.bitPick,Ne.symm sep]

end Query

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.canonical
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.order
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.one_probe
