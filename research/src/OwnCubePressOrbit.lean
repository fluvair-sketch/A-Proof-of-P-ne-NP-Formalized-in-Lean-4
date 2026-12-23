import OwnCubePressResult

/-! Real two-row dynamics. Label true by the actual failure of
the last archived code and false by the actual failure of the
base code. The installed uniform solver need not output these
literal codes. Its reply agrees on every original check. -/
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

open Feedback.Native (defend demand)
open Weave.OddCube (Corner)
open Bundle (Record Process)
open Port (Board Dialogue)
open Saturation hiding W

namespace Orbit
variable {m : Machines} {p x y : Bits}

def label (x y : Bits) (b : Bool) := if b then x else y
def issued (m : Machines) (p x y v : Bits) := m.B.fn (Implicit.request p x y v)
def move (m : Machines) (p x y v : Bits) := defend m.R.fn p (issued m p x y v)

structure Pair (m : Machines) (p x y c d : Bits) : Prop where
  distinct : x≠y
  valid : p∈Shore.dom
  left : Fault p c x
  right : Fault p d y

theorem separate (ne : x≠y) : Function.Injective (label x y) := by
  intro a b
  cases a <;> cases b <;> simp [label,ne,Ne.symm ne]

variable {c d : Bits}
theorem Pair.answer (h : Pair m p x y c d) (b : Bool) :
    Fault p (label c d b) (label x y b) ∧
    defend m.R.fn p (label c d b)=label x y b := by
  have ok : Fault p (label c d b) (label x y b) := by
    cases b
    · exact h.right
    exact h.left
  exact ⟨ok,forced_answer h.valid m.check ok⟩

theorem Pair.travel (h : Pair m p x y c d) (b : Bool) :
    let out := issued m p x y (label x y b)
    let old := label c d (!b)
    Fault p out (label x y (!b)) ∧ move m p x y (label x y b)=label x y (!b) ∧
    ∀ z, demand p out z ↔ demand p old z := by
  have step : issued m p x y (label x y b)=m.F (pair p (label x y (!b))) := by
    rw [issued,m.program,Implicit.chooseBy]
    cases b <;> simp [label,Ne.symm h.distinct]
  have ref := (h.answer (!b)).1
  have act : Fault p (issued m p x y (label x y b)) (label x y (!b)) := by
    rw [step];exact Implicit.total m.allCases ref
  refine ⟨act,forced_answer h.valid m.check act,fun z => ?_⟩
  rw [act.pass h.valid,ref.pass h.valid]

theorem Pair.step (h : Pair m p x y c d) (b : Bool) :
    move m p x y (label x y b)=label x y (!b) := (h.travel b).2.1

theorem Pair.twice (h : Pair m p x y c d) (b : Bool) :
    move m p x y (move m p x y (label x y b))=label x y b := by
  rw [h.step,h.step,Bool.not_not]

theorem Pair.repeated (h : Pair m p x y c d) (b : Bool) (k : ℕ) :
    (move m p x y)^[2*k] (label x y b)=label x y b ∧
    (move m p x y)^[2*k+1] (label x y b)=label x y (!b) := by
  have once : (move m p x y)^[2*k] (label x y b)=label x y b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,Function.iterate_add_apply,Function.iterate_succ_apply,
        Function.iterate_one,h.twice,ih]
  exact ⟨once,by rw [Function.iterate_succ_apply',once,h.step]⟩

theorem Pair.decode (h : Pair m p x y c d) :
    (∀ k, ∃ read : Bits → Bool, ∀ b, read ((move m p x y)^[k] (label x y b))=b) ∧
    (¬∃ read : Bits → Bool, ∀ k b, read ((move m p x y)^[k] (label x y b))=b) ∧
    ∃ read : Bool → Bits → Bool, ∀ k b,
      read (decide (k%2=1)) ((move m p x y)^[k] (label x y b))=b := by
  let read (odd : Bool) (v : Bits) := (decide (v=x)) ^^ odd
  have dec (b) : decide (label x y b=x)=b := by cases b <;> simp [label,Ne.symm h.distinct]
  have run (k b) : read (decide (k%2=1)) ((move m p x y)^[k] (label x y b))=b := by
    unfold read
    rcases Nat.mod_two_eq_zero_or_one k with eq|eq
    · rw [eq,show k=2*(k/2) by omega,(h.repeated b _).1,dec]
      cases b <;> rfl
    rw [eq,show k=2*(k/2)+1 by omega,(h.repeated b _).2,dec]
    cases b <;> rfl
  refine ⟨fun k => ⟨_,run k⟩,?_,read,run⟩
  rintro ⟨f,all⟩
  have a := all 1 true
  rw [Function.iterate_one,h.step] at a
  exact Bool.false_ne_true ((all 0 false).symm.trans a)

end Orbit

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.Pair.travel
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.Pair.repeated
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.Pair.decode
