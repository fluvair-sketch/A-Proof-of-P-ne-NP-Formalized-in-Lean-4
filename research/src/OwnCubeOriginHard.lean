import OwnCubeOriginSwitch

/-! SAT on the actual off-diagonal entry and ordinary equality
after one more bit. The input formula is produced uniformly in FP
from any SAT word for a fixed comparison layout. No oracle or
promise about the source word is needed. -/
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

open Complexity.SAT BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open Pairs (Input)
namespace IndexSAT.Switch
variable {p : Bits} {n : ℕ} (P : Pairs p n) (x y : Input n) {φ : CNF}

theorem at_gate (tail : Bits) :
    CNF.eval ((tape P x++check y)++tail) (board P φ)=true ↔
      (x=y ∨ Assignment.get tail 0=true) ∧ CNF.eval tail (Guard.out φ)=true := by
  have result : Valid x (check y++tail) ↔ x=y := by
    rw [←valid_eval P,check,truth]
    exact (live_iff P x y (fun i => !(y i))).symm.trans (test_all P x y)
  rw [List.append_assoc,holds,result,←at_cut,←List.append_assoc,List.drop_left' (full_size P x y)]

theorem sealed_iff (shape : φ.Is3CNF) :
    Live (board P φ).encode ((tape P x++check y)++[false]) ↔ x=y := by
  constructor
  · rintro ⟨w,⟨⟨ψ,e,_,ok⟩,_⟩,rest,all⟩
    have eq := CNF.encode_injective e
    subst ψ
    subst w
    rw [List.append_assoc _ [false] rest,at_gate] at ok
    exact ok.1.resolve_right (by simp [Assignment.get])
  intro e
  have eq : CNF.eval [false] (Guard.out φ)=true :=
    (CNF.eval_append_replicate_false [] 1 (Guard.out φ)).trans (Guard.empty_eval _ shape _)
  refine extendible (legal P φ) ?_ (List.prefix_refl _) ((at_gate P x y _).mpr ⟨.inl e,eq⟩)
  rw [List.length_append,full_size,List.length_singleton]
  exact Nat.succ_le_succ (enough P φ)

def target (z : Bits) := (Lift.canonical z).choose
def encode (z : Bits) := (block P).encode++CodeWindows.shift (key p n) (Guard.word z)
def question (z : Bits) := pair (encode P z) (tape P x++check y)

theorem canonical (z : Bits) :
    (target z).Is3CNF ∧ (z∈SAT.language ↔ (target z).Satisfiable) := by
  obtain ⟨e,shape⟩ := (Lift.canonical z).choose_spec
  refine ⟨shape,?_⟩
  rw [←Guard.depends,Guard.exact e,Guard.gate]
  rfl

theorem printed (z : Bits) : encode P z=(board P (target z)).encode := by
  rw [encode,board,CNF.encode_append,Guard.exact (Lift.canonical z).choose_spec.1,
    CodeWindows.shift_formula];rfl

theorem produces : encode P∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (CodeWindows.shift_fp (UnaryFn.const _) Guard.word_fp)

theorem question_fp : question P x y∈FP :=
  mem_FP_pair (produces P) (constFn_mem_FP _)

theorem meaning (z : Bits) :
    Live (encode P z) (tape P x++check y) ↔ x=y ∨ z∈SAT.language := by
  rw [printed,unsealed P x y (canonical z).1,(canonical z).2]

theorem closed (z : Bits) :
    Live (encode P z) ((tape P x++check y)++[false]) ↔ x=y := by
  rw [printed,sealed_iff P x y (canonical z).1]

theorem reduction (ne : x≠y) :
    question P x y∈FP ∧
      (∀ z, question P x y z∈PNP.PrefixLanguage.language ↔ z∈SAT.language) ∧
      (∀ z, ¬Live (encode P z) ((tape P x++check y)++[false])) := by
  refine ⟨question_fp P x y,fun z => ?_,fun z => mt (closed P x y z).mp ne⟩
  rw [question,PNP.PrefixLanguage.language,mem_pairLang_pair,meaning,or_iff_right ne]

theorem complete (ne : x≠y) :
    NPComplete {z | Live (encode P z) (tape P x++check y)} := by
  have e : {z | Live (encode P z) (tape P x++check y)}=SAT.language := by
    ext z
    rw [Set.mem_ofPred_eq,meaning,or_iff_right ne]
  rw [e]
  exact SAT.NPComplete_language
end IndexSAT.Switch

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.sealed_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.reduction
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.complete
