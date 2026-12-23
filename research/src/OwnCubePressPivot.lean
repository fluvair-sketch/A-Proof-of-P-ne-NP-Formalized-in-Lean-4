import OwnCubePressClock

/-! Identify the first released price with the original one-pulse
kernel comparison and the actual two-failure negative ring. In
contrast the terminal all-open panel has even total charge and
cannot be the record of any single negative ring. -/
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

open Weave.OddCube (Corner)
open Bundle (Record Process)
open Port (Board Dialogue)
open Saturation hiding W
open Feedback.Native (demand)

variable {s : Supply} {m : Machines} {q : Process m} {G R : Bits → Bits}
    {K u h n : ℕ} {x : Qualified m.A} {board : Board (3*u)} {y : Bits} {T : Finset Bits}
    {r : Record q m.A x.val board} {e : Corner ↪ Slot (3*u)}
    {d : Dialogue Bool (2^(3*u)-1) 0}
    {P : Pairs (Shore.page m.A x.val) n}
    {f : Slot (3*u) → Input n} {b : Fin (4*(3*u)) → Fin n}

local notation "ori" => Weave.OddCube.origin

open FinalWeave.Kernel (Panel trace charge overlay pulse)
open FinalWeave.Cube (signAt opposite)
open Feedback.Native (defend)
variable {z : Bits}

theorem no_odd_trace {A B : Panel} (before : SecondExchange.total K15Code.f A=1)
    (after : FinalWeave.Kernel.charge B=false) {w : ℕ} {a b : Bits → Bits}
    (c : Feedback.Native.Ring w a b) (tag : ℕ → Corner × Corner) (g : Fin w → Bool) :
    FinalWeave.Kernel.trace A tag (signAt c g) c.n≠B := by
  intro eq
  have test := congrArg FinalWeave.Kernel.charge eq
  rw [FinalWeave.Kernel.telescope,FinalWeave.Kernel.neutral before,opposite,after] at test
  cases h : signAt c g 0 <;> rw [h] at test <;> contradiction

def Turning (s : Supply) (r : Record q m.A x.val board) (e : Corner ↪ Slot (3*u))
    (y z : Bits) (P : Pairs (Shore.page m.A x.val) n) (f : Slot (3*u) → Input n)
    (dir : Bool) :=
  let read := fun t => sectionCube s P z f (opened r t) dir e
  let j := r.clock r.last
  let a := Implicit.chooseBy m.F board.page (board.row (e ori)) y
  let b := defend m.R.fn board.page
  (∀ t, Price s (replay s P z f (opened r t) dir) (opened r t)) ∧
  opened r (j+2)=∅ ∧ opened r (j+1)={r.last} ∧ opened r 0=Finset.univ ∧
  read (j+2)=Plate.original r e ∧
  read (j+1) = overlay (read (j+2)) (pulse (ori,ori)) ∧
  SecondExchange.total K15Code.f (read (j+2))=1 ∧
  SecondExchange.total K15Code.f (read (j+1))≠1 ∧
  read 0=(fun _ _ => true) ∧
  ∃ c : Feedback.Native.Ring (Shore.width board.page) a b, SquareRing board e y a b c ∧
    (∀ g, FinalWeave.Kernel.trace (read (j+2)) (fun _ => (ori,ori)) (signAt c g) c.n=read (j+1)) ∧
    ∀ tag g, FinalWeave.Kernel.trace (read (j+2)) tag (signAt c g) c.n≠read 0

set_option maxHeartbeats 1600000 in
theorem pivot (aligned : Plate.Aligned s m q G K u x board y h T r e d)
    (pos : 0<u) (sat : z∈SAT.language) (inj : Function.Injective f) (dir : Bool) :
    Turning (x:=x) s r e y z P f dir := by
  obtain ⟨ρ,contract⟩ := Shore.contract
  obtain ⟨idx⟩ := aligned.stage.early
  obtain ⟨start,_,atOne,_,toggle,one,ne,all,_⟩ := (aligned.exact ρ contract).2.2 idx
  obtain ⟨_,_,_,_,c,law,_⟩ := aligned.joint.compact
  obtain ⟨empty,unit,whole⟩ := times r
  have link := calendar (s:=s) (P:=P) contract aligned.stage.reference.1.1.1 sat inj r e idx
  let j := r.clock r.last
  have first := (link (j+2) dir).trans start
  have next := (link (j+1) dir).trans atOne
  have oldOne : SecondExchange.total K15Code.f (sectionCube s P z f (opened r (j+2)) dir e)=1 :=
    by rw [link];exact one
  dsimp only [Turning]
  refine ⟨fun _ => section_price s P z dir f _ pos inj sat,
    empty,unit,whole,first,?_,oldOne,?_,(link 0 dir).trans all,c,law,fun g => ?_,?_⟩
  · rw [link,link];exact toggle
  · rw [link];exact ne
  · rw [first,aligned.initial,next]
    exact aligned.joint.test.encoded c g
  exact no_odd_trace oldOne (different_counts s P sat inj r e aligned.latest dir).2.2.2 c

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.no_odd_trace
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.pivot
