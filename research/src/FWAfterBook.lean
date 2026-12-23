import FWAfterChoice

/-! Fixed gate and one set of locations for every still possible
    change. Each actual submission is quantified after the encoding.
    The same signed test asks about either one of its two raw row names. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open BarrierRoundTrip
open LoopMax (preserves)
variable {G J B g : Bits → Bits} {gate : Three.Gate}

def paired (t : Three.Test) (gate : Three.Gate) (w : Book t.exponent)
    (a : Slot t.exponent) (U : Finset (Slot t.exponent))
    (b : Address (Shore.width t.page) w a U) (c e r j : Bits) :=
  ∃ k, alignedRows t.page c e r j gate w a U b k ∧
    Loop.triggered t gate w a (b.code r) (b.code j) (b.site k)

theorem pair_test (t : Three.Test) (built : ∀ x, Thread.Built x (g x))
    (cheap : Three.ExactGate g gate) (no : t.page∉Shore.Q)
    {w : Book t.exponent} {a : Slot t.exponent} {U : Finset (Slot t.exponent)}
    (b : Address (Shore.width t.page) w a U)
    (fee : c.length≤t.page.length^3) (s : Turn t.page c d r e j) :
    paired t gate w a U b c e r j := by
  obtain ⟨k,pair⟩ := align b built cheap fee s
  exact ⟨k,pair,Loop.resume t built (fun _ => (cheap.2 _).1)
    (fun _ => (cheap.2 _).2) no pair.1⟩

def response (t : Three.Test) (G J B : Bits → Bits) (gate : Three.Gate)
    (w : Book t.exponent) (a : Slot t.exponent) (U : Finset (Slot t.exponent)) :=
  let p := t.page
  let c := t.chosen
  ∃ b : Address (Shore.width p) w a U,
    (∀ d r, move p c d r →
      let e := normalized G B p c d r
      let j := J (read p c e)
      G (Complexity.pair p e)=e ∧ Turn p c d r e j ∧ paired t gate w a U b c e r j) ∧
    (∀ d : Bits, d.length≤p.length^3 → ¬preserves p d c →
      let r := J (read p d c)
      let v := G (Complexity.pair p d)
      let j := J (read p c v)
      ClosedChange G p c d r v ∧ lost p c v j ∧ blocked_loss p c d v j ∧
        ∃ k, Loop.triggered t gate w a (b.code r) (b.code j) (b.site k)) ∧
    (∀ d r e j, Turn p c d r e j → paired t gate w a U b c e r j)

theorem ready (t : Three.Test) (law : Loop.liftSpec G) (find : Find J) (improve : Improve B)
    (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (top : LastStep.maximal t.page t.chosen) (no : t.page∉Shore.Q)
    (w : Book t.exponent) (a : Slot t.exponent) (U : Finset (Slot t.exponent))
    (big : 0<t.exponent) (prec : 4*t.exponent≤q) (ok : Accurate w q)
    (low : w.total q≤q*2^t.exponent)
    (room : 2*((2^t.exponent+1)^(Shore.width t.page)) < 2^(2^t.exponent/2-3)) :
    response t G J B gate w a U := by
  obtain ⟨b⟩ := encode w a U big prec ok low room
  refine ⟨b,?_,?_,fun _ _ _ _ s => pair_test t built cheap no b top.1 s⟩
  · intro d r step e j
    obtain ⟨fixed,got⟩ := turn law find improve top step
    exact ⟨fixed,got,pair_test t built cheap no b top.1 got⟩
  intro d fee gain r v j
  have step : move t.page t.chosen d r := ⟨fee,find _ _ _ gain⟩
  have upgrade := closure law top step
  have miss : lost t.page t.chosen v j := find _ _ _ (must_lose top upgrade.gain)
  have diff : r≠j := fun h => step.2.2.2 (h.symm ▸ miss.2.1)
  obtain ⟨k,cross⟩ := b.separate step.2.1 miss.1 diff
  exact ⟨upgrade,miss,upgrade.all_losses _ miss,k,Loop.resume t built
    (fun _ => (cheap.2 _).1) (fun _ => (cheap.2 _).2) no cross⟩

/-- The witness-only obligation: it suffices to respond at one actual
    change selected after the book, not every abstract comparison. -/
theorem three (t : Three.Test) (law : Loop.liftSpec G) (find : Find J) (improve : Improve B)
    (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (top : LastStep.maximal t.page t.chosen)
    (w : Book t.exponent) (a : Slot t.exponent) (U : Finset (Slot t.exponent))
    (big : 0<t.exponent) (prec : 4*t.exponent≤q) (ok : Accurate w q)
    (room : 2*((2^t.exponent+1)^(Shore.width t.page)) < 2^(2^t.exponent/2-3))
    (action : move t.page t.chosen d r)
    (handoff : let e := normalized G B t.page t.chosen d r
               let j := J (read t.page t.chosen e)
               Turn t.page t.chosen d r e j →
               (∃ b, paired t gate w a U b t.chosen e r j) →
                 Three.available t.machine t.pad) :
    t.Result g gate w q := by
  by_cases high : q*2^t.exponent<w.total q
  · exact .inr (.inl high)
  refine .inr (.inr ?_)
  by_contra no
  obtain ⟨b,force,_⟩ := ready t law find improve built cheap top no w a U big prec ok
    (le_of_not_gt high) room
  obtain ⟨_,facts,h⟩ := force d r action
  exact no (Three.to_code (handoff facts ⟨b,h⟩))

end
end FinalWeave.After
#print axioms FinalWeave.After.pair_test
#print axioms FinalWeave.After.ready
#print axioms FinalWeave.After.three
