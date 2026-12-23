import OwnCubeOriginQuant
import OwnPortContext

/-! The SAT prefix is exactly the original binary list packet.
A fixed formula position reads a distinguishing bit of one
address pair. It does not read a fictitious decoded array. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Pairs (Input)
open Complexity.SAT
open Feedback.Native (pack)
namespace IndexSAT
variable {p : Bits} {n : ℕ} (P : Pairs p n) (x : Input n) (i : Fin n)

def base (p : Bits) (n : ℕ) :=
  delimit p ++ delimit (List.replicate n true)
def distance (p : Bits) (n : ℕ) := 2*p.length+4+(Shore.width p+2)*n
def tape := pack p (P.first x)
def offset := Implicit.pivot (P.row i false) (P.row i true)
def atBit := (base p n).length+(i.val*Shore.width p+offset P i)
def sign := Implicit.letter (P.row i true) (offset P i)
def literal : Lit := ⟨sign P i,atBit P i⟩

theorem shape : tape P x=base p n++(P.first x).flatten := by
  rw [tape,pack,pair,pair,P.size,base,List.append_assoc]

theorem size : (tape P x).length=distance p n := P.initial_size x

theorem pivot :
    offset P i<Shore.width p ∧ Implicit.letter (P.row i false) (offset P i)≠sign P i := by
  have ne : P.row i false≠P.row i true := fun eq =>
    Bool.false_ne_true (P.different _ _ _ _ eq).2
  exact Implicit.coordinate (P.required i false) (P.required i true) ne

theorem within : atBit P i<distance p n := by
  have len : (base p n).length=2*p.length+2+(2*n+2) := by
    simp [base,delimit_length]
  have lo := (pivot P i).1
  have step := Nat.mul_le_mul_right (Shore.width p) i.isLt
  rw [Nat.succ_mul] at step
  rw [atBit,distance,Nat.add_mul,Nat.mul_comm (Shore.width p) n,len]
  omega

theorem read (suffix : Bits) :
    Assignment.get (tape P x++suffix) (atBit P i)=Implicit.letter (P.row i (x i)) (offset P i) := by
  have bound := (within P i).trans_eq (size P x).symm
  have pos : (base p n).length≤atBit P i := Nat.le_add_right ..
  have elem : ((P.first x).flatten.drop (i.val*Shore.width p)).take (Shore.width p)
      = P.row i (x i) := by
    have h := Feedback.Native.flatten_row (P.typed x) (i.isLt.trans_eq (P.size x).symm)
    simpa only [Feedback.Native.row,Pairs.first,List.getElem_ofFn,Fin.eta] using h
  have cut := (pivot P i).1
  rw [Assignment.get,List.getElem?_append_left bound,shape,List.getElem?_append_right pos,
    atBit,Nat.add_sub_cancel_left,Implicit.letter,←elem,←List.getElem?_drop]
  have part := List.take_append_drop (Shore.width p) ((P.first x).flatten.drop (i.val*Shore.width p))
  have small : offset P i<(((P.first x).flatten.drop (i.val*Shore.width p)).take (Shore.width p)).length := by
    rw [elem,(member.mp (P.required i (x i))).1]
    exact cut
  exact congrArg (fun b : Option Bool => b.getD false)
    ((congrArg (fun l : Bits => l[offset P i]?) part.symm).trans (List.getElem?_append_left small))

theorem eval (suffix : Bits) :
    Lit.eval (tape P x++suffix) (literal P i)=x i := by
  have ne := (pivot P i).2
  simp only [literal,Lit.eval,read]
  cases h : x i
  · cases l : Implicit.letter (P.row i false) (offset P i) <;>
      cases r : sign P i <;> simp [l,r] at ne ⊢
  change _ = true
  unfold sign
  cases Implicit.letter (P.row i true) (offset P i) <;> rfl

end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.within
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.read
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.eval
