import OwnCubePressScan

/-! The consistency scan sees exactly the two unit assignments,
plus two fixed atoms on fresh variables. Both components of the
control are read from the actual final encoded formula. -/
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

namespace Shared.Scan
open Feasible.Pins (atIndex extra)
variable {E : ℕ}
def triple (a : Lit) : Clause := [a,a,a]
def labels (x : Input E) : List Lit :=
  (List.range E).map (fun i => ⟨Assignment.get (List.ofFn x) i,i⟩)
def shifted (a : Lit) : Lit := ⟨a.sign,a.var+2⟩
def markAt (i : Fin E) (b : Bool) : Lit := ⟨b,i.val+2⟩

theorem as_units (x : Input E) : Binary.units x=(labels x).map triple := by
  simp only [Binary.units,extra,labels,List.length_ofFn,List.map_map];rfl

theorem member (x : Input E) (a : Lit) :
    (∃ v∈labels x, a=shifted v) ↔ ∃ i, a=markAt i (x i) := by
  have val (i : Fin E) : Assignment.get (List.ofFn x) i.val=x i := by
    have len : i.val<(List.ofFn x).length := by simp
    simp only [Assignment.get,List.getElem?_eq_getElem len,List.getElem_ofFn,Option.getD_some]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let j : Fin E := ⟨i,List.mem_range.mp hi⟩
    refine ⟨j,?_⟩
    rw [←val];rfl
  rintro ⟨i,rfl⟩
  refine ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,?_⟩
  rw [←val];rfl

theorem all_marks (xs : List Lit) (k : ℕ) (a : Lit) :
    mark ((Fan.part k (xs.map triple)).mapVar (·+1)) a ↔
      a=Lit.pos 1 ∨ ∃ l∈xs, a=shifted l := by
  induction xs generalizing k with
  | nil =>
    rw [List.map_nil,Fan.part_nil]
    simp only [CNF.mapVar,List.map_cons,List.map_nil,Clause.mapVar,mark_cons]
    simp [mark,Lit.pos,Lit.mapVar]
  | cons v xs ih =>
    rw [List.map_cons,triple,Fan.part_cons]
    let φ := (Fan.part (k+1) (xs.map triple)).mapVar (·+1)
    change mark ([Lit.negVar 1,shifted v,Lit.pos (k+1)]::
      [Lit.negVar (k+1),shifted v,shifted v]::φ) a ↔ _
    rw [mark_cons,mark_cons,show mark φ a ↔ _ from ih (k+1)]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    tauto

theorem describe (x y : Input E) (a : Lit) :
    mark (arena (Binary.code x y)) a ↔
      a=blank ∨ a=Lit.pos 1 ∨ (∃ i, a=markAt i (x i)) ∨ (∃ i, a=markAt i (y i)) := by
  have eq : Switch.target (Binary.code x y)=Binary.puzzle x y :=
    CNF.encode_injective ((Lift.canonical _).choose_spec.1.symm.trans
      (Twin.direct rfl (Binary.legal x y)))
  rw [arena,eq,pinFirst,List.cons_append,List.nil_append,mark_cons]
  have tail := all_marks (labels x++labels y)
    (Guard.counter (Binary.puzzle x y)) a
  rw [List.map_append,←as_units,←as_units] at tail
  rw [show (Guard.out (Binary.puzzle x y))=
      Fan.part (Guard.counter (Binary.puzzle x y)) (Binary.units x++Binary.units y) from rfl,tail]
  simp only [List.mem_append,or_and_right,exists_or,member,blank]

def expected (x : Input E) (j : ℕ) :=
  if j=0 then false else if j=1 then true else Assignment.get (List.ofFn x) (j-2)

theorem correct_sign (x : Input E) {a : Lit} (data : mark (arena (Binary.code x x)) a ∨ a=blank) :
    a.sign=expected x a.var := by
  rw [describe] at data
  rcases data with (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)|rfl
  · rfl
  · rfl
  · have len : i.val<(List.ofFn x).length := by simp
    simp [markAt,expected,Assignment.get,List.getElem?_eq_getElem len]
  · have len : i.val<(List.ofFn x).length := by simp
    simp [markAt,expected,Assignment.get,List.getElem?_eq_getElem len]
  rfl
end Shared.Scan

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.all_marks
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.describe
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.correct_sign
