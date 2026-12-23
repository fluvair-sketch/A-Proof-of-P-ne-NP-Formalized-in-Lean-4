import OwnCubePressFaces

/-! Combine the actual marked failure pair with the very same
retained core and threshold in Press.result. The candidate
used for the SAT reduction is the literal archived code, and
every flip is implemented by the installed pair of algorithms. -/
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

open Feedback.Native (defend)
open FinalWeave.Cube (Core)
namespace Orbit

theorem physical (aligned : Plate.Aligned s m q G K u x board y h T r e d) :
    let p := Shore.page m.A x.val
    let c := (r.code r.last).encode
    let a := board.row (e ori)
    Pair m p a y c board.base ∧ Core p T ∧ a∈T ∧ y∈T := by
  have core := aligned.stage.trail.final.core
  have left : Fault (Shore.page m.A x.val) (r.code r.last).encode (board.row (e ori)) := by
    rw [aligned.latest];exact r.correct r.last
  have right := aligned.stage.data.data.pivot.extra
  rw [aligned.stage.packet] at right
  exact ⟨⟨aligned.stage.data.data.pivot.outside _,NativeSafety.uniformCompactDomain_own _ _,
    left,right⟩,core,(compulsory left).2 _ core,(compulsory right).2 _ core⟩

def SameTime (s : Supply) (m : Machines) (p a y c d : Bits) (T : Finset Bits)
    (P : Pairs p n) (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)) (z : Bits) :=
  Pair m p a y c d ∧ Core p T ∧ a∈T ∧ y∈T ∧
  (∀ bit, Works p T a y bit (issued m p a y (label a y bit))) ∧
  (∀ (α : Type) (tag : Bool → α), (∃ out : α → Bits, ∀ bit, Works p T a y bit (out (tag bit))) ↔
      Function.Injective tag) ∧
  (∀ dir k S, through m a y c d P z f e k S=sectionCube s P z f S dir e) ∧
  ∀ i j, i≠j →
    let F := fibre (middle P z) (queryWord P (f i) (f j))
    let old := fun v => ¬demand p c v
    (∀ bit, F bit → old (defend m.R.fn p (label c d bit))) ∧
    old a ∧ ¬old (move m p a y a) ∧ ¬Closed m p a y c d F old ∧
    (∀ C, Closed m p a y c d F C → C a ∧ C y) ∧
    ∀ k, seen m p a y c d F (2*k+1) y ∧ ¬follows m p a y c d F (2*k+1)

theorem at_once {z : Bits}
    (aligned : Plate.Aligned s m q G K u x board y h T r e d)
    (yes : z∈SAT.language) (inj : Function.Injective f) :
    SameTime s m (Shore.page m.A x.val) (board.row (e ori)) y
      (r.code r.last).encode board.base T P f e z := by
  obtain ⟨real,core,left,right⟩ := physical aligned
  obtain ⟨answers,_,exact⟩ := two_needed real core
  exact ⟨real,core,left,right,answers,exact,
    fun dir k S => panel real s P z yes f e k S dir,
    fun i j ne => escaped real P z yes _ _ (fun eq => ne (inj eq))⟩

theorem no_common (aligned : Plate.Aligned s m q G K u x board y h T r e d) :
    let p := Shore.page m.A x.val
    let a := board.row (e ori)
    (∀ bit, ∃ code, Works p T a y bit code) ∧ ¬∃ code, ∀ bit, Works p T a y bit code := by
  obtain ⟨real,core,left,right⟩ := physical aligned
  exact ⟨fun bit => ⟨_,every_request real T bit⟩,fun code => core.whole (simultaneous code)⟩

end Orbit

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.physical
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.at_once
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.no_common
