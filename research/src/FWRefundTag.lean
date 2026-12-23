import FWLastCapacity
import OwnCubeRefundResult

/-! Keep the entire numerical bank, including the inputs to squaring.
    Does this lower the number of tags for the last-row locator?
    Layout and packet are fixed. No internal TM state is supplied. -/
namespace FinalWeave.RefundTag
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (answer)
open Feedback.Native (demand)
open PNP.Weaving (Supply)
open PNP.Replay (Slot Run)
open Pairs (Input)
open _root_.Weave.OddCube (Corner)
open scoped Classical
noncomputable section
variable {p c : Bits} {u n t b : ℕ} {F H R : Bits → Bits} {T : Finset Bits}
    {e : Corner ↪ Slot (3*u)}

def bank (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (R : Bits → Bits) (c : Bits) :=
  Refund.initial s P (R (Complexity.pair p c)) f

theorem positive (a : Trail.Final F H p (t+1) T)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (fee : c.length≤p.length^3) :
    R (Complexity.pair p c)∈SAT.language := by
  obtain ⟨k,lt,bad⟩ := Borrow.last_row a fee
  exact (src p valid c).mpr ⟨_,a.core.typed _ (a.rows _ lt).2.1.1,bad⟩

theorem fixed_bank (a : Trail.Final F H p (t+1) T)
    (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f)
    (fee : c.length≤p.length^3) :
    bank s P f R c =
      Refund.Bank.mk (Refund.allOn (3*u)) (Refund.allOn (3*u)+Refund.allOn (3*u)-1) := by
  have sat := positive a src valid fee
  unfold bank Refund.initial
  rw [Refund.before s P _ f inj,ite_eq_left sat,Refund.start_positive s P _ f inj sat]

theorem every_round (a : Trail.Final F H p (t+1) T)
    (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f)
    (fee : c.length≤p.length^3) {i j : Slot (3*u)} (ne : i≠j) (k : ℕ) :
    let B := bank s P f R c
    (B.roundsAt i j k).square i j=4*((2:ℝ)^(3*u)-1) ∧
    (B.roundsAt i j k).square i i=4*((2:ℝ)^(3*u)-1)+1 ∧
    (B.roundsAt i j k).output i j=1 := by
  intro B
  have sat := positive a src valid fee
  obtain ⟨same,out⟩ := Refund.cycles s P (R (Complexity.pair p c)) f inj ne k
  obtain ⟨off,diag⟩ := Refund.income s P (R (Complexity.pair p c)) f inj ne
  rw [ite_eq_left sat] at off
  have hold : B.roundsAt i j k=B := same
  exact ⟨by rw [hold];exact off,by rw [hold];exact diag.trans (congrArg (·+1) off),out⟩

/-- A reader may use the entire bank, hence any deterministic function
    of the two tables, their products, credits, and repeated returns. -/
def with_bank (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (e : Corner ↪ Slot (3*u)) (F H R : Bits → Bits) (T : Finset Bits) (t b : ℕ) :=
  ∃ (tag : Fin (t+1) → Input b)
    (read : Run (3*u) → Refund.Bank (3*u) → Input b → Bits),
    ∀ k : Fin (t+1),
      let c := answer F H p k.val
      let r := read (LastStep.account s P f e R c) (bank s P f R c) (tag k)
      r∈T ∧ ¬demand p c r

theorem unchanged (a : Trail.Final F H p (t+1) T)
    (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f) :
    with_bank s P f e F H R T t b ↔ LastStep.locator s P f e F H R T t b := by
  constructor
  · rintro ⟨tag,read,law⟩
    let J := Refund.allOn (3*u)
    refine ⟨tag,fun h => read h (Refund.Bank.mk J (J+J-1)),fun k => ?_⟩
    have h := law k
    dsimp only at h
    rw [fixed_bank a s P f src valid inj (a.rows _ k.isLt).2.1.2.1] at h
    exact h
  rintro ⟨tag,read,law⟩
  exact ⟨tag,fun h _ => read h,law⟩

theorem price (a : Trail.Final F H p (t+1) T)
    (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f)
    (pos : 0<u) :
    with_bank s P f e F H R T t b ↔ t+1≤2^b :=
  (unchanged a s P f src valid inj).trans (LastStep.exact_tags a s P f src valid inj pos)

end
end FinalWeave.RefundTag
#print axioms FinalWeave.RefundTag.positive
#print axioms FinalWeave.RefundTag.fixed_bank
#print axioms FinalWeave.RefundTag.every_round
#print axioms FinalWeave.RefundTag.unchanged
#print axioms FinalWeave.RefundTag.price
