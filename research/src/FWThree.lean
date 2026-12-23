import FWShorePocket
import FWShoreControl
import FWShoreUpstream

/-! A single native packet and the actual controlled comparison. The
    handoff to the feature code is a premise to be established, not a
    new axiom or a consequence of having many interchangeable indices. -/
namespace FinalWeave.Three
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open FinalWeave.ShoreGuard
open Pairs (Input)
open PNP.Replay (Book Slot Accurate)
open _root_.Weave.OddCube (Corner origin)
open BarrierRoundTrip
open scoped Classical
noncomputable section

set_option maxHeartbeats 3500000

abbrev Gate := Endgame.Gate
variable {j n E b q : ℕ} {g R : Bits → Bits} {d : Gate}

structure Test where
  size : ℕ
  machine : TM size
  pad : ℕ
  columns : ℕ
  layout : Pairs (Shore.page machine pad) columns
  exponent : ℕ
  source : Bits → Bits
  chosen : Bits
  points : Slot exponent → Input columns
  distinct : Function.Injective points
  reduction : Press.SourceTest source
  short : chosen.length ≤ (Shore.page machine pad).length^3

namespace Test
variable (t : Test)
def page := Shore.page t.machine t.pad
def packet := Select.packet t.machine t.pad
def query (i j : Slot t.exponent) := Press.queryWord t.layout (t.points i) (t.points j)
def base := Press.middle t.layout (t.source (Complexity.pair t.page t.chosen))
def switch (i j : Slot t.exponent) :=
  Press.firstP t.base (t.query i j) ∧ ¬Press.firstNP t.base (t.query i j)

theorem switched (i j : Slot t.exponent) (neq : i≠j) :
    t.switch i j ↔ ¬Crossing.Full t.page t.chosen := by
  have valid : t.page∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own _ _
  have h := (Press.crossed t.layout (t.source (Complexity.pair t.page t.chosen))
    (t.points i) (t.points j)).2.2
  exact h.trans ((and_iff_right (t.distinct.ne neq)).trans
    (Press.source_iff t.reduction valid))

theorem fallback (i j : Slot t.exponent) (neq : i≠j) (off : ¬t.switch i j) :
    t.page ∈ Shore.Q := by
  have good : Crossing.Full t.page t.chosen :=
    Classical.byContradiction fun no => off ((t.switched _ _ neq).mpr no)
  exact (Shore.original _).mpr ⟨good.1,_,t.short,good.2⟩

/-- A prospective receipt specifies the feature tests once, before
    quantifying over all groups of original facts. -/
def ticket (e : Features) := affordable t.machine t.pad e ∧ checked t.machine t.pad e

def challenge (d : Gate) (e : Input t.exponent ≃ Slot t.exponent)
    (x z : Input t.exponent) (v : Paid.Vec t.exponent) :=
  Mask.value e d x z v=1 ∧ t.switch (e x) (e z)

def Result (g : Bits → Bits) (d : Gate) (u : Book t.exponent) (q : ℕ) :=
  (∃ x : Input t.exponent, 3 ≤ Angle.charge g d x) ∨
    q*2^t.exponent < u.total q ∨ t.page ∈ Shore.Q

/-- The gate does not have to supply a completed circuit. We need one
    feature menu and the local check. Swapping the menu at each small D
    would be a different statement. -/
theorem trilemma (built : ∀ x, Thread.Built x (g x))
    (reliable : ∀ x, Plain.sound x (g x) (d x)) (wide : 3≤t.exponent)
    (shortTag : b<t.exponent) (tag : Input t.exponent → Input b)
    (e : Input t.exponent ≃ Slot t.exponent) (u : Book t.exponent)
    (bits : 4*t.exponent≤q) (ok : Accurate u q)
    (handoff : ∀ x z v, Mask.Corner u tag e x z v →
      t.challenge d e x z v → ∃ r, t.ticket r) :
    t.Result g d u q := by
  by_cases low : u.total q ≤ q*2^t.exponent
  · obtain ⟨x,z,v,corner⟩ := Mask.corner_exists wide shortTag tag e u bits ok low
    by_cases bad : 3≤Angle.charge g d x
    · exact .inl ⟨x,bad⟩
    have on := (Mask.diagnostic corner built reliable).2.2.2 (lt_of_not_ge bad)
    have ne : e x ≠ e z := by
      intro same
      have a := corner.2.2.2.1
      rw [same,corner.2.2.2.2] at a
      exact zero_ne_one a
    right; right
    by_cases turn : t.switch (e x) (e z)
    · obtain ⟨r,price,pass⟩ := handoff x z v corner ⟨on,turn⟩
      exact small_code price pass
    exact t.fallback _ _ ne turn
  exact .inr (.inl (lt_of_not_ge low))

def Spill (e : Features) := obstructionAt t.packet e (traceSet t.packet)

/-- Exact escape left by a failure of the three outcomes. -/
theorem remaining (built : ∀ x, Thread.Built x (g x))
    (reliable : ∀ x, Plain.sound x (g x) (d x)) (wide : 3≤t.exponent)
    (shortTag : b<t.exponent) (tag : Input t.exponent → Input b)
    (e : Input t.exponent ≃ Slot t.exponent) (u : Book t.exponent)
    (bits : 4*t.exponent≤q) (ok : Accurate u q)
    (escape : ¬ t.Result g d u q) :
    (∃ x z v, Mask.Corner u tag e x z v ∧ t.challenge d e x z v) ∧
    (∀ r, affordable t.machine t.pad r → t.Spill r) := by
  constructor
  · by_contra no
    exact escape (t.trilemma built reliable wide shortTag tag e u bits ok
      (fun x z v c hit => (no ⟨x,z,v,c,hit⟩).elim))
  exact fun _ cheap => every_cheap_fails
    (fun yes => escape (.inr (.inr yes))) cheap

end Test
end
end FinalWeave.Three
#print axioms FinalWeave.Three.Test.switched
#print axioms FinalWeave.Three.Test.trilemma
#print axioms FinalWeave.Three.Test.remaining
