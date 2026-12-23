import OwnCubePressBridge

/-! Couple the release to the one code at the latest actual
transition, including its real failed check. Test the shortest
full code on those same indices as a negative control. -/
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

def Coupled (s : Supply) (G R : Bits → Bits) (r : Record q m.A x.val board)
    (P : Pairs (Shore.page m.A x.val) n) (e : Corner ↪ Slot (3*u))
    (f : Slot (3*u) → Input n) (b : Fin (4*(3*u)) → Fin n) :=
  let p := Shore.page m.A x.val
  let c := (r.code r.last).encode
  let z := R (pair p c)
  let ref := R (pair p (G p))
  let rule := Context.lift G p r.Early
  e ori=r.last ∧ Fault p c (board.row (e ori)) ∧
  z∈SAT.language ∧ mismatch P z f e ∧ twist P z f e ∧ Recovered s P z f b ∧
  (∀ dir,
    realCube s P z f e dir true=Plate.original r e ∧
    realCube s P z f e dir false=Plate.result r e rule ∧
    SecondExchange.total K15Code.f (realCube s P z f e dir true)=1 ∧
    SecondExchange.total K15Code.f (realCube s P z f e dir false)≠1) ∧
  (Crossing.Full p (G p) ∧ p.length^3<(G p).length ∧ ¬twist P ref f e ∧
    ∀ dir, realCube s P ref f e dir false=Plate.original r e ∧
      plane s P ref dir false f=plane s P ref dir true f) ∧
  (p∈Shore.Q ↔ ∃ a : Bits, a.length≤p.length^3 ∧ ¬twist P (R (pair p a)) f e) ∧
  (∀ a : Bits, a.length≤p.length^3 → twist P (R (pair p a)) f e)

set_option maxHeartbeats 1200000 in
theorem archive (test : SourceTest R) (big : 2≤u)
    (aligned : Plate.Aligned s m q G K u x board y h T r e d)
    (group : Refund.OnGroup s P m.D.fn T
      (R (pair (Shore.page m.A x.val) (r.code r.last).encode)) f b) :
    Coupled (x:=x) s G R r P e f b := by
  let p := Shore.page m.A x.val
  let c := (r.code r.last).encode
  let z := R (pair p c)
  let ref := R (pair p (G p))
  have valid : p∈Shore.dom := NativeSafety.uniformCompactDomain_own _ _
  have fault : Fault p c (board.row (e ori)) := by rw [aligned.latest];exact r.correct _
  obtain ⟨yes,mis,turn,paid⟩ := trigger test valid fault group big e
  have inj := group.1.matching.distinct
  have regular := aligned.stage.reference.1
  have full : Crossing.Full p (G p) := regular.1.1
  have rule := regular.2.2.1 r.Early
  have quiet : ¬twist P ref f e := fun flip =>
    (same_candidate P f e test valid inj (G p)).2.1.mp flip full
  have total := whole_page P f e test valid inj
  refine ⟨aligned.latest,fault,yes,mis,turn,paid,fun dir => ?_,
    ⟨full,regular.2.1,quiet,fun dir => ?_⟩,total,fun a short => ?_⟩
  · obtain ⟨old,one⟩ := fixed_entry s P z f e r inj dir
    obtain ⟨new,ne⟩ := released_entry s P z f e r inj dir rule yes
    exact ⟨old,new,one,ne⟩
  · have equal : cube P ref f e false=cube P ref f e true := not_not.mp quiet
    have no : ref∉SAT.language := fun sat => quiet ((crossed_iff P ref f e inj).2.mpr sat)
    constructor
    · rw [physical_cube,equal,same_initial P ref f e r inj]
    rw [before,after,Refund.before s P ref f inj,if_neg no,Refund.final s P ref f inj]
  exact Classical.byContradiction fun absent =>
    Shore.no x.property (total.mpr ⟨a,short,absent⟩)

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.archive
