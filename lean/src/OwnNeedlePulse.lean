import OwnNeedleFlat

/-! The selected block deposits its low comparison result in
slot zero and a high-index flag two wires later. Even the blocks
shifted by one contribute only zeroes. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits)
open scoped Classical
noncomputable section

def pulse (d j : ℕ) (b : Bool) :=
  List.replicate (3*j) false ++ [b,false,true,false] ++ List.replicate (3*(d-j-1)) false

variable {x : Bits} {d j k i s : ℕ} {b : Bool}

theorem pulse_size (d j : ℕ) (h : j<d) (b : Bool) : (pulse d j b).length=3*d+1 := by
  simp only [pulse,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem signals (h : j<d) (l : k<d) (b : Bool) :
    (pulse d j b)[3*k]?=some (if k=j then b else false) ∧
    (pulse d j b)[3*k+2]?=some (decide (k=j)) := by
  unfold pulse
  rcases lt_trichotomy k j with y|rfl|y
  · rw [ite_eq_right (ne_of_lt y),decide_eq_false (ne_of_lt y)]
    rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simp;omega),
      List.getElem?_append_left (by simp;omega),List.getElem?_append_left (by simp;omega)]
    simp [show 3*k<3*j by omega,show 3*k+2<3*j by omega]
  · rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
    simp
  rw [ite_eq_right (ne_of_gt y),decide_eq_false (ne_of_gt y)]
  by_cases next : k=j+1
  · subst k
    rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by simp),
      List.getElem?_append_right (by simp;omega)]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    rw [show 3*(j+1)-3*j=3 by omega,show 3*(j+1)+2-(3*j+4)=1 by omega]
    simp [show 1<3*(d-j-1) by omega]
  rw [List.getElem?_append_right (by simp;omega),List.getElem?_append_right (by simp;omega)]
  simp [show 3*k-(3*j+4)<3*(d-j-1) by omega,
    show 3*k-(3*j+2)<3*(d-j-1) by omega]

private theorem off_exact (len : x.length=s) : Fires (data x s) (off s) false :=
  ⟨false,false,zero len,zero len,rfl⟩

private theorem quiet (len : x.length=s) (big : 4≤s) (n : ℕ) :
    Flat (data x s) (pile s n) (List.replicate (3*n) false) := by
  have step : Flat (data x s) (plain s) [false,false,false] :=
    .cons ⟨false,true,zero len,one len (i:=s+3) (by omega) (by omega),rfl⟩
      (.cons (off_exact len) (.cons (off_exact len) .nil))
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [pile,List.replicate_succ,List.flatten_cons,show 3*(n+1)=3+3*n by omega,List.replicate_add]
    exact step.combine ih

private theorem pick (len : x.length=s) (big : 4≤s) (get : x[i]?=some b) :
    Flat (data x s) (picked s i) [b,false,true,false] := by
  have low := (List.getElem?_eq_some_iff.mp get).choose
  have i₀ : 0<x.length := by omega
  have bit : (data x s)[0]?=some x[0] := (early len (by omega)).trans (List.getElem?_eq_getElem i₀)
  have left := (early len (show i<s by omega)).trans get
  have right := one len (i:=2*s-1-i) (by omega) (by omega)
  refine .cons ⟨b,true,left,right,?_⟩ (.cons ⟨true,x[0],one len (i:=s) le_rfl (by omega),bit,?_⟩
    (.cons ⟨true,false,one len (i:=2*s-1) (by omega) (by omega),zero len,rfl⟩
      (.cons (off_exact len) .nil)))
  · cases b <;> rfl
  · cases x[0] <;> rfl

theorem deposit (d j : ℕ) (len : x.length=s) (big : 4≤s) (get : x[i]?=some b) :
    RawCircuit.evalAux? (blocks s d j i) (data x s).toArray =
      some (data x s ++ pulse d j b).toArray :=
  (((quiet len big j).combine (pick len big get)).combine (quiet len big (d-j-1))).run

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.signals
#print axioms CoastlineQ.Own.Needle.deposit
