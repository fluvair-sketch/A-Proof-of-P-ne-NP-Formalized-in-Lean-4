import OwnCubePressFourRead

/-! Exactly which pins among the four original controls matter.
Every assignment on a strict subset extends. All four high together
have the truth of the arbitrary SAT source. This is a statement
about these four controls, not arbitrary internal variables. -/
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
open Shore hiding Bits
variable {z : Bits} {S : Finset ℕ} {f : TotalAssignment}

def accepts (z : Bits) (S : Finset ℕ) (f : TotalAssignment) :=
  ∃ a : TotalAssignment, CNF.evalTotal a (Scope.source (Fourth.input z))=true ∧
    ∀ i∈S, a i=f i

def fill (S : Finset ℕ) (f : TotalAssignment) : TotalAssignment :=
  fun i => if i∈S then f i else false

theorem pins (z : Bits) (sub : S⊆Finset.range 4) (f : TotalAssignment) :
    accepts z S f ↔ (S=Finset.range 4 → Fourth.high f → z∈SAT.language) := by
  have definition : Scope.source (Fourth.input z)=Fourth.board (Tandem.middle z) :=
    Fourth.represents _
  constructor
  · rintro ⟨a,pass,eq⟩ full hi
    rw [definition,Fourth.actual] at pass
    subst S
    apply (Fourth.truth z).mp
    apply Fourth.hard pass
    unfold Fourth.high
    rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
    exact hi
  intro enough
  have off (i : ℕ) (ge : 4 ≤ i) : i∉S := fun hit => ge.not_gt (Finset.mem_range.mp (sub hit))
  have key : Fourth.key (fill S f) := by
    simp [Fourth.key,fill,off 4 le_rfl,off 5 (by decide)]
  have full (hit : Fourth.high (fill S f)) : Tandem.test (Tandem.middle z) := by
    have each (i : ℕ) (lt : i<4) : i∈S ∧ f i=true := by
      have on : fill S f i=true := by
        rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
        · exact hit.1
        · exact hit.2.1
        · exact hit.2.2.1
        exact hit.2.2.2
      by_cases h : i∈S
      · exact ⟨h,by simpa [fill,h] using on⟩
      simp [fill,h] at on
    have same : S=Finset.range 4 := Finset.Subset.antisymm sub
      (fun i h => (each i (Finset.mem_range.mp h)).1)
    exact (Fourth.truth z).mpr (enough same ⟨(each 0 (by decide)).2,(each 1 (by decide)).2,
      (each 2 (by decide)).2,(each 3 (by decide)).2⟩)
  obtain ⟨a,pass,agree⟩ := Fourth.realize key full
  refine ⟨a,by rw [definition,Fourth.actual];exact pass,fun i mem => ?_⟩
  have small := Finset.mem_range.mp (sub mem)
  rw [agree _ (by omega),fill,ite_eq_left mem]

theorem threshold (z : Bits) :
    (∀ S : Finset ℕ, S⊆Finset.range 4 → S.card≤3 → ∀ f, accepts z S f) ∧
    (accepts z (Finset.range 4) (fun _ => true) ↔ z∈SAT.language) := by
  refine ⟨fun S sub small f => (pins z sub f).mpr ?_,?_⟩
  · intro eq
    rw [eq,Finset.card_range] at small
    omega
  rw [pins z (Finset.Subset.refl _)]
  simp [Fourth.high]

theorem stored (z : Bits) (t : Scope.Probe (Scope.Arity.arity (Fourth.input z)))
    (small : t.1.1.val<4 ∧ t.2.1.1.val<4 ∧ t.2.2.1.val<4)
    (consistent : ∃ f, Scope.marked f t) :
    Overall.observed (Fourth.middle z) (Scope.site t) true := by
  obtain ⟨f,a,b,c⟩ := consistent
  let S : Finset ℕ := {t.1.1.val,t.2.1.1.val,t.2.2.1.val}
  have sub : S⊆Finset.range 4 := by
    intro i mem
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at mem
    rw [Finset.mem_range]
    rcases mem with rfl|rfl|rfl
    · exact small.1
    · exact small.2.1
    exact small.2.2
  obtain ⟨g,ok,agree⟩ := (threshold z).1 S sub Finset.card_le_three f
  apply (Scope.Arity.task_data _ t).mpr
  exact ⟨g,ok,(agree _ (by simp [S])).trans a,
    (agree _ (by simp [S])).trans b,(agree _ (by simp [S])).trans c⟩
end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.pins
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.threshold
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.stored
