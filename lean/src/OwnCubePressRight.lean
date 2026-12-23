import OwnCubePressRotate

/-! With another rank-one projection at exactly the same prices,
the second port alone supplies the entire extracted diagonal.
Adjacent physical times are allowed. -/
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

namespace Charges
open Bundle (Record Process)
open Port (Board)
variable {E j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board E} (r : Record q A l B)
    {h : Slot E}

theorem on_diagonal (gap : r.clock h+2≠r.clock r.last+1) :
    jump r id (reverse r h)=0 := by
  ext i a
  rw [jump,Matrix.of_apply,id_eq,Matrix.zero_apply,sub_eq_zero]
  by_cases main : a=r.last
  · subst a
    rw [anchor,anchor]
    have clean := (times r).1
    have one := (times r).2.1
    by_cases off : i=r.last <;> simp [headEntry,off,one,clean]
  rw [other r main,other r main]
  have before : r.clock a≠r.clock r.last := fun eq => main (r.injective eq)
  by_cases aeq : a=h
  · subst a
    simp [before,gap]
  simp [aeq]

theorem on_other (ne : h≠r.last) : jump r (bypass r h) (reverse r h)= -1 := by
  ext i a
  rw [jump,Matrix.of_apply,bypass,Matrix.neg_apply,Matrix.one_apply]
  by_cases main : a=r.last
  · subst a
    rw [ite_eq_left rfl,other r ne,other r ne]
    by_cases top : i=r.last <;> simp [top]
  rw [ite_eq_right main,anchor,anchor]
  obtain ⟨step,empty⟩ := one_step r a
  by_cases eq : i=a
  · subst i
    simp [headEntry,main,step,empty]
  simp [headEntry,step,eq]

theorem sends_right (large : 2≤E) :
    ∃ (X : ℕ → Square E) (b : Slot E → Slot E),
      (∀ t, Project (X t) ∧ (X t).rank=1) ∧ (∀ i, b i≠i) ∧
      jump r id X=0 ∧ jump r b X= -1 := by
  obtain ⟨h,ne,gap⟩ := next_gap r large
  refine ⟨reverse r h,bypass r h,good r h,fun i => ?_,on_diagonal r gap,on_other r ne⟩
  by_cases main : i=r.last
  · subst i;simp [bypass,ne]
  simp [bypass,main,Ne.symm main]
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.on_diagonal
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.on_other
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.sends_right
