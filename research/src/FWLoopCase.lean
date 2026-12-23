import FWLoopStable

/-! Revisit the original three alternatives. The gate comparison is
    pinned at the actual first release. It remains after arbitrary common
    messages or, when there is no message, even on two half masks. -/
namespace FinalWeave.Loop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open WeftOutside (outside fits fork common)
open scoped Classical
noncomputable section
variable {p z c : Bits} {F H R : Bits → Bits} {t E n q : ℕ} {T D : Finset Bits} {A : List Bits}

open BarrierRoundTrip
variable {g : Bits → Bits} {d : Three.Gate} {b : ℕ}

def triggered (t : Three.Test) (d : Three.Gate) (w : Book t.exponent)
    (a : Slot t.exponent) (x y : Vec t.exponent) (i : Slot t.exponent) :=
  let e := Mask.enumeration t.exponent
  silentAt w a x y i ∧ marked d a i x y ∧
    t.challenge d e (e.symm i) (e.symm a) (x-y)

theorem resume (t : Three.Test) (built : ∀ v, Thread.Built v (g v))
    (safe : ∀ v, Plain.sound v (g v) (d v))
    (low : ∀ v : Input t.exponent, Angle.charge g d v<3)
    (no : t.page∉Shore.Q) {w : Book t.exponent} {a i : Slot t.exponent}
    {x y : Vec t.exponent} (test : silentAt w a x y i) :
    triggered t d w a x y i := by
  have ne : i≠a := fun eq => test.2.2.1 (eq.symm ▸ test.2.1)
  have on := activated test built safe (low _)
  refine ⟨test,on,on.1,?_⟩
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact Classical.byContradiction fun off => no (t.fallback _ _ ne off)

/-- It suffices to supply the old menu handoff only at one anchored
    challenge surviving a chosen summary. The implication is conditional. -/
theorem three (t : Three.Test) (built : ∀ v, Thread.Built v (g v))
    (safe : ∀ v, Plain.sound v (g v) (d v)) (wide : 0<t.exponent)
    (w : Book t.exponent) (bits : 4*t.exponent≤q) (ok : Accurate w q)
    (a : Slot t.exponent) (aux : Vec t.exponent → Input b)
    (few : 2*(b+2)<2^t.exponent)
    (handoff : ∀ x y i, Mask.mass x=0 → Mask.mass y=0 → aux x=aux y →
      triggered t d w a x y i → Three.available t.machine t.pad) :
    t.Result g d w q := by
  by_cases hole : ∃ v : Input t.exponent, 3≤Angle.charge g d v
  · exact .inl hole
  by_cases more : q*2^t.exponent<w.total q
  · exact .inr (.inl more)
  refine .inr (.inr ?_)
  by_contra no
  have low (v : Input t.exponent) : Angle.charge g d v<3 :=
    lt_of_not_ge (fun e => hole ⟨v,e⟩)
  obtain ⟨x,y,i,hx,hy,eq,miss⟩ := arbitrary a aux few wide bits ok (le_of_not_gt more)
  exact no (Three.to_code (handoff x y i hx hy eq (resume t built safe low no miss)))

def remaining (t : Three.Test) (d : Three.Gate) (w : Book t.exponent) (a : Slot t.exponent) :=
  (∃ x y i, MergeLimit.half x ∧ MergeLimit.half y ∧ triggered t d w a x y i) ∧
  (∀ b, 2*(b+2)<2^t.exponent → ∀ aux : Vec t.exponent → Input b,
    ∃ x y i, Mask.mass x=0 ∧ Mask.mass y=0 ∧ aux x=aux y ∧ triggered t d w a x y i) ∧
  (∀ (A : List Bits) (T : Finset Bits) (B : Vec t.exponent → Finset Bits),
    (∀ x, ask t.page A T (B x)) → ∀ b, ∀ aux : Vec t.exponent → Input b,
    (peaks t.page A T).card * 2^(b+1)<need t.exponent →
    ∃ x y i c, Mask.mass x=0 ∧ Mask.mass y=0 ∧ aux x=aux y ∧
      fits t.page A (B x) c ∧ fits t.page A (B y) c ∧ triggered t d w a x y i)

theorem residual (t : Three.Test) (built : ∀ v, Thread.Built v (g v))
    (safe : ∀ v, Plain.sound v (g v) (d v)) (wide : 3≤t.exponent)
    (w : Book t.exponent) (bits : 4*t.exponent≤q) (ok : Accurate w q)
    (a : Slot t.exponent) (miss : ¬t.Result g d w q) : remaining t d w a := by
  have low (v : Input t.exponent) : Angle.charge g d v<3 :=
    lt_of_not_ge (fun e => miss (.inl ⟨v,e⟩))
  have cheap : w.total q≤q*2^t.exponent := le_of_not_gt (fun h => miss (.inr (.inl h)))
  have no : t.page∉Shore.Q := fun h => miss (.inr (.inr h))
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,y,i,hx,hy,test⟩ := half a wide bits ok cheap
    exact ⟨x,y,i,hx,hy,resume t built safe low no test⟩
  · intro b few aux
    obtain ⟨x,y,i,hx,hy,eq,test⟩ := arbitrary a aux few (by omega) bits ok cheap
    exact ⟨x,y,i,hx,hy,eq,resume t built safe low no test⟩
  intro A T B legal b aux size
  obtain ⟨x,y,i,c,hx,hy,eq,l,r,test⟩ :=
    withHistory a (by omega) bits ok cheap B legal aux size
  exact ⟨x,y,i,c,hx,hy,eq,l,r,resume t built safe low no test⟩

end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.resume
#print axioms FinalWeave.Loop.three
#print axioms FinalWeave.Loop.residual
