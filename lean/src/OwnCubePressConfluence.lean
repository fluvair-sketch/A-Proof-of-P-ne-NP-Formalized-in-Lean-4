import OwnCubePressNet

/-! Link the uniform all-degree test to the same retained comparison
under the global hypothesis. The two states cannot tell the
labelled inputs apart. The global reader has an actual separating
probe with at least three states. The re-encoded signatures are
also distinguished; they are not asserted to inherit blindness. -/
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

open PNP.TriangleSimulation (inventory)
open Saturation hiding W
variable {ρ : Polynomial ℕ} {D : Bits → Bits}

def Contrast (s : Supply) (x : Qualified m.A) (ρ : Polynomial ℕ) (D : Bits → Bits)
    (P : Pairs (Shore.page m.A x.val) n) (f : Slot (3*u) → Input n)
    (b : Fin (4*(3*u)) → Fin n) (e : Corner ↪ Slot (3*u)) :=
  ∀ i j : Input (3*u), i≠j →
    let p := Shore.page m.A x.val
    let a := Shared.Binary.puzzle i i
    let c := Shared.Binary.puzzle j i
    let v := (Mask.focused m.A x.val a.encode).encode
    let w := (Mask.focused m.A x.val c.encode).encode
    Shared.Applications m.A x.val ρ D a c ∧
    Shared.Binary.matching a.encode c.encode ∧
    Shared.view s.reader.level (D (pair p v))≠Shared.view s.reader.level (D (pair p w)) ∧
    (∃ z∈inventory s.reader.level, 3≤z.size ∧
      z.answer (Shared.request a.encode)≠z.answer (Shared.request c.encode)) ∧
    mismatch P a.encode f e ∧ twist P a.encode f e ∧
    ¬mismatch P c.encode f e ∧ ¬twist P c.encode f e ∧
    Refund.Active s P a.encode f b ∧
    (∀ dir, SecondExchange.total K15Code.f (realCube s P a.encode f e dir false)≠1 ∧
      SecondExchange.total K15Code.f (realCube s P c.encode f e dir false)=1)

set_option maxHeartbeats 2100000 in
theorem confluence (aligned : Plate.Aligned s m q G K u x board y h T r e d)
    (test : Shared.Second D) (contract : Drop.Contract ρ)
    {z : Bits} (group : Refund.OnGroup s P m.D.fn T z f b)
    (large : 22≤u) (closed : Shared.Binary.BlindAt u) :
    Contrast (m:=m) s x ρ D P f b e := by
  have full : 2^u≤(Shore.page m.A x.val).length := by
    rw [←aligned.stage.packet,aligned.stage.data.size]
    exact Nat.le_mul_of_pos_left _ m.pos
  obtain ⟨_,_,run,_⟩ := m.dec
  have real := Shared.Binary.on_original_page test contract (Cylinder.alive m.A run) large full
  have exp := aligned.stage.reference.1.2.2.1 r.Early
  have inj := group.1.matching.distinct
  intro i j ne
  let a := Shared.Binary.puzzle i i
  let c := Shared.Binary.puzzle j i
  have joint := real i j ne
  obtain ⟨_,_,_,_,yes,no,native⟩ := joint
  have matchAll := Shared.Binary.preserves (Shared.Binary.read_iff.mp (closed i j)) i
  have visible := distinguishes s _ _ yes no
  have encoded := distinguishes s _ _ native.2.2.2.2.2.2.1 native.2.2.2.2.2.2.2
  obtain ⟨a₁,a₂⟩ := crossed_iff P a.encode f e inj
  obtain ⟨c₁,c₂⟩ := crossed_iff P c.encode f e inj
  have ma := a₁.mpr yes
  have mc := mt c₁.mp no
  refine ⟨real i j ne,matchAll,encoded,Shared.Binary.larger matchAll visible,
    ma,a₂.mpr yes,mc,mt c₂.mp no,Refund.activated group.1 (by omega) _ yes,fun dir => ?_⟩
  exact ⟨(unit_test s P a.encode f e r inj dir exp).1.mpr ma,
    not_not.mp (mt (unit_test s P c.encode f e r inj dir exp).1.mp mc)⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.confluence
