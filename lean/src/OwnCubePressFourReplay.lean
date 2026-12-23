import OwnCubePressFourBridge

/-! Compare all recorded response increments, not only the last
panel. The alternate printer takes the public middle word. The
output bits of the original reader on every signed comparison,
each eight-corner slice and the entire Replay.Run agree exactly.
No equality of internal machine configurations is asserted. -/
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
variable {n E : ℕ} {p : Bits} {reader : Reader}
    (s : Supply) (P : Pairs p n) (z : Bits) (dir : Bool)
    (f : Slot E → Input n) (S : Finset (Slot E)) (e : Corner ↪ Slot E)

theorem advance (control : Handles reader) (v : Bits) :
    read s reader dir false (pair (package P z) v)=true ↔
      s.reader.answers (IndexSAT.formula P).encode v=true ∨ z∈SAT.language := by
  rw [read,Bool.or_eq_true,Bool.and_eq_true,answer_iff,answer_iff]
  simp only [permission,ticket,package,token,PNP.PrefixLanguage.language,mem_pairLang_pair,
    pairFst_pair,pairSnd_pair,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,true_and]
  have a := control P v
  rw [s.correct]
  split
  · next h => simp [allowed,←a,h]
  next h => simp [allowed,←a,h]

def response (reader : Reader) (x y : Input n) (k : ℕ) :=
  read s reader dir (decide (n+n<k))
    (pair (package P z) (tape P x++(IndexSAT.check y).take k))

theorem responds (control : Handles reader) (x y : Input n) (k : ℕ) :
    response s P z dir reader x y k=Switch.response s P x y z k := by
  apply Bool.eq_iff_iff.mpr
  by_cases before : k≤n+n
  · rw [response,decide_eq_false (not_lt.mpr before),advance s P z dir control,
      Switch.before _ _ _ _ _ before];rfl
  have after := lt_of_not_ge before
  rw [response,decide_eq_true after,List.take_of_length_le ((len y).le.trans after.le)]
  rw [show tape P x++IndexSAT.check y=queryWord P x y from rfl,
    same_answer P z control s dir dir true,locked_bit,Switch.after _ _ _ _ _ after]

def history (reader : Reader) (k : ℕ) : Square E :=
  Matrix.of fun i j => if response s P z dir reader (f i) (f j) k then 1 else 0

theorem at_all (control : Handles reader) :
    history s P z dir f reader=Refund.answers s P z f := by
  funext k
  ext i j
  simp only [history,Refund.answers,Matrix.of_apply,responds s P z dir control]

def finalPlane (reader : Reader) : Square E :=
  Matrix.of fun i j =>
    if read s reader dir (decide (i∉S)) (pair (package P z) (queryWord P (f i) (f j)))
    then 1 else 0

def panel (reader : Reader) : FinalWeave.Kernel.Panel := fun i j =>
  decide (∃ h, read s reader dir (decide (e i∉S)) (pair (package P z) (row P f e i h))=true ∧ h≠j)

theorem tables (control : Handles reader) (old : Bool) :
    finalPlane s P z dir f S reader=sectionPlane s P z f S old ∧
    panel s P z dir f S e reader=sectionCube s P z f S old e := by
  constructor
  · ext i j
    simp only [sectionPlane,plane,finalPlane,Matrix.of_apply,same_answer P z control s dir old]
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [panel,sectionCube,realCube,decide_eq_true_iff,decide_eq_true_iff]
  refine exists_congr fun h => and_congr_left fun _ => ?_
  rw [row,same_answer P z control s dir old]

def replayAt (reader : Reader) : Run E where
  replay := ⟨1,fun _ => -history s P z dir f reader 0⟩
  fast := ⟨n+n+1,fun i => if i.val=n+n then
    finalPlane s P z dir f S reader-history s P z dir f reader (n+n)
    else history s P z dir f reader (i.val+1)-history s P z dir f reader i.val⟩

theorem entire (control : Handles reader) (old : Bool) :
    replayAt s P z dir f S reader=replay s P z f S old := by
  have last : finalPlane s P z dir f S reader=sectionPlane s P z f S old := by
    ext i j
    simp only [sectionPlane,plane,finalPlane,Matrix.of_apply,same_answer P z control s dir old]
  rw [replayAt,replay,at_all s P z dir f control,last]

end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.advance
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.responds
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.tables
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.entire
