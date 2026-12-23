import WholeMarker

/-! The actual locations in the public pair code. All indices
are zero based here. The physical head numbers cells from one. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

def preamble := delimit (Elevator.Middle.wire (Elevator.Middle.one false))++delimit [false]
def place (i : ℕ) := 10+2*i
theorem layout (u v : W) :
    print u v=preamble++(doubleBits u++([false,true]++v)) := by
  simp only [print,preamble,board,jobs,Complexity.pair,delimit,List.append_assoc,doubleBits]
theorem take_col (u v : W) (l : i<u.length) :
    (print u v).take (place i)=preamble++doubleBits (u.take i) ∧
    (print u v)[place i]?=some (Assignment.get u i) := by
  let left := preamble++doubleBits (u.take i)
  have k : left.length=place i := by
    rw [show left=preamble++doubleBits (u.take i) from rfl,List.length_append,
      doubleBits_length,List.length_take,min_eq_left l.le,show preamble.length=10 from rfl];rfl
  have q : u=u.take i++(u[i]::u.drop (i+1)) := by
    rw [←List.drop_eq_getElem_cons l,List.take_append_drop]
  have e : print u v=left++(u[i]::u[i]::(doubleBits (u.drop (i+1))++([false,true]++v))) := by
    rw [layout]
    have t : doubleBits u=doubleBits (u.take i)++(u[i]::u[i]::doubleBits (u.drop (i+1))) :=
      (congrArg doubleBits q).trans (by simp only [doubleBits,List.flatMap_append,List.flatMap_cons,List.cons_append,List.nil_append])
    rw [t];simp only [left,List.append_assoc,List.cons_append]
  rw [e,←k,List.take_left,List.getElem?_append_right le_rfl,Nat.sub_self]
  simp [left,Assignment.get,l]
theorem data_length (x : W) : (col false (compress x)).length=count x := by rw [parsed,shape]

theorem direct (l : i<count x) :
    (compress x)[place i]?=some (decide (¬supported x i false)) :=
  (take_col (column false x) (column true x) (l.trans_eq (shape x false).symm)).2.trans (congrArg some (read _ _ l))
theorem agree_prefix (n : count x=count y) (l : i<count x)
    (q : ∀ j < i, supported x j false ↔ supported y j false) :
    (compress x).take (place i)=(compress y).take (place i) := by
  have a := (take_col (column false x) (column true x) (l.trans_eq (shape x false).symm)).1
  have b := (take_col (column false y) (column true y) (l.trans_eq (n.trans (shape y false).symm))).1
  have t : (column false x).take i=(column false y).take i := by
    refine List.ext_getElem (by simp [shape,n]) ?_
    intro j g h
    have m : j < i := by simp at g;exact g.1
    rw [List.getElem_take,List.getElem_take]
    simp only [column,Assignment.ofFn,List.getElem_map,List.getElem_range]
    exact decide_eq_decide.mpr (not_congr (q j m))
  rw [compress,compress,a,b,t]

namespace Sensor
variable {φ : CNF}
theorem tall (d : Bool) (φ : CNF) (l : v.length=2) : 9<count (raw d φ v) := by
  have t := answer d φ v l
  have h := (verdict _).mp t.1
  by_contra! n
  have p := invisible h 9 n (!Assignment.get v 1)
  have q := (t.2.2.2.2.2 _).mp ((recovers _ _ _).mpr p)
  revert q;cases Assignment.get v 1 <;> decide

theorem lower (d b : Bool) (φ : CNF) (l : v.length=2) :
    count (raw d φ v)≤count (raw b φ v) := by
  have t (b) := (verdict (raw b φ v)).mp (answer b φ v l).1
  have k := tall b φ l
  apply least (t d)
  intro i e c
  exact (other d b _ _ (by omega : i≠6) c).mpr (invisible (t b) i e c)
theorem equal_length (d b : Bool) (φ : CNF) (l : v.length=2) :
    count (raw d φ v)=count (raw b φ v) :=
  le_antisymm (lower _ _ _ l) (lower _ _ _ l)

theorem stamped (d : Bool) (φ : CNF) (l : v.length=2) :
    (panel d φ v)[22]?=some (decide (¬(d=true ∧ φ.Satisfiable))) := by
  have k := tall d φ l
  have q : supported (raw d φ v) 6 false ↔ d=true ∧ φ.Satisfiable :=
    (semantic (typed d φ v) _ _).trans (alternate d φ v l)
  exact (direct (x:=raw d φ v) (i:=6) (by omega)).trans
    (congrArg some (decide_eq_decide.mpr (not_congr q)))
end Sensor
end
end KnotRoundTrip.Next.Overall
