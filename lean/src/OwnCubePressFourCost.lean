import OwnCubePressFourReplay

/-! Uniform board production, ticket preparation, and readout are
three different tasks. The board and the ticket are available
in FP without a collapse. Deciding the active ticket on this
family is equivalent to deciding the original SAT language. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared.Four
open PNP.Transfer (Reader)
open _root_.Weave.OddCube (Corner)
open Bundle (Record Process)
open Port (Board)
open _root_.Weave.Anchored (Rows Accepts)

def pack (x : Bits) := pair (Fourth.middle (pairSnd x)) (pairFst x)
theorem print_all : pack∈FP := by
  have a := mem_FP_comp pairSnd_mem_FP Fourth.first_fp
  have b := mem_FP_pair a pairFst_mem_FP
  exact b

theorem generated {n : ℕ} {p : Bits} (P : Pairs p n) (z : Bits) :
    pack (pair (IndexSAT.formula P).encode z)=package P z := by
  rw [pack,pairSnd_pair,pairFst_pair];rfl

theorem hard (dir : Bool) :
    NPComplete {v | Live (output dir v) (label false true)} := by
  have upper : {v | Live (output dir v) (label false true)} ≤ₚ PNP.PrefixLanguage.language :=
    ⟨_,mem_FP_pair (printed dir).1 (constFn_mem_FP (label false true)),
      fun v => (mem_pairLang_pair Live (output dir v) (label false true)).symm⟩
  have lower : SAT.language ≤ₚ {v | Live (output dir v) (label false true)} :=
    ⟨_,Fourth.first_fp,fun z => ((read_only.2.2 dir).2 z).symm⟩
  exact NPComplete.of_mem_of_reduction SAT.NPHard_language
    (upper.mem_NP PNP.PrefixLanguage.mem_NP) lower

theorem priced (dir : Bool) :
    (∃ a : Bits → Prop, FPPred a ∧ ∀ z,
      a (Fourth.middle z) ↔ Live (output dir (Fourth.middle z)) (label false true)) ↔
       Complexity.P=Complexity.NP := by
  constructor
  · rintro ⟨a,ok,read⟩
    apply SAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    exact (ok.comp Fourth.first_fp).of_iff (fun z => (read z).trans ((read_only.2.2 dir).2 z))
  intro equal
  have use := (hard dir).mem_P_iff_P_eq_NP.mpr equal
  exact ⟨_,exists_decisionFn_of_mem_P use,fun _ => Iff.rfl⟩

variable {n E u j l : ℕ} {p z : Bits} {reader : Reader}
    {m : Machines} {q : Process m} {A : TM j} {B : Board (3*u)}
    (s : Supply) (P : Pairs p n) (dir : Bool)

def Audited (reader : Reader) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (e : Corner ↪ Slot (3*u)) (r : Record q A l B) (z : Bits) :=
  (∀ old S,
    panel s P z dir f S e reader=sectionCube s P z f S old e ∧
    replayAt s P z dir f S reader=replay s P z f S old) ∧
  (∀ t, Price s (replayAt s P z dir f (opened r t) reader) (opened r t)) ∧
  (∀ t, SecondExchange.total K15Code.f (panel s P z dir f (opened r t) e reader)=1 ↔
    opened r t=∅) ∧
  let H := fun t => replayAt s P z dir f (opened r t) reader
  Charges.ChargesAt r s H 1 ∧ Charges.ChargesAt r s H 0

theorem priced_run (control : Handles reader) {f : Slot (3*u) → Input n}
    (r : Record q A l B) (e : Corner ↪ Slot (3*u)) (latest : e Weave.OddCube.origin=r.last)
    (pos : 0<u) (inj : Function.Injective f) (sat : z∈SAT.language) :
    Audited s dir reader P f e r z := by
  have eq (S) := entire s P z dir f S control false
  have mask (S) := (tables s P z dir f S e control false).2
  refine ⟨fun old S => ⟨(tables s P z dir f S e control old).2,
    entire s P z dir f S control old⟩,fun t => ?_,fun t => ?_,?_⟩
  · rw [eq]; exact section_price s P z false f _ pos inj sat
  · rw [mask]; exact detected r false latest inj sat t
  have same : (fun t => replayAt s P z dir f (opened r t) reader)=
      (fun t => replay s P z f (opened r t) false) := funext (fun _ => eq _)
  dsimp only
  rw [same]
  exact Charges.on_actual r s P f pos sat inj false

end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.print_all
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.hard
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.priced
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.priced_run
