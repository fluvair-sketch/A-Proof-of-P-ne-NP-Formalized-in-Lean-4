import RingAddress
import InformationCut

/-! A syntactic control for the interpretation of first contact.
Every positive public word has an odd number of zeroes, because
each formula bit occurs twice, the delimiter contributes exactly
one zero, and the remaining length field is all ones. -/
namespace Elevator.PublicParity
open Complexity BarrierRoundTrip PNP.TriangleSimulation
open scoped Classical
noncomputable section
abbrev Bits := List Bool

theorem zeros (x : Bits) (m : ℕ) :
    (pair x (List.replicate m true)).count false = 2*x.count false+1 := by
  induction x with
  | nil => simp [pair,List.count_replicate]
  | cons a x ih =>
    rw [pair_cons_eq,List.count_cons,List.count_cons,List.count_cons,ih]
    cases a <;> simp <;> omega

theorem odd {y : Bits} (yes : y∈Circuit.closed) : y.count false % 2=1 := by
  obtain ⟨a,p,_⟩ := yes
  have e := congrArg (fun w : Bits => w.count false) p.1
  rw [zeros] at e
  omega

def changeAt (l : Bits) (b : Bool) (r : Bits) := l ++ (b::r)

theorem single {l r : Bits} {b : Bool} (yes : changeAt l b r∈Circuit.closed) :
    changeAt l (!b) r∉Circuit.closed := by
  intro h
  have q := odd yes
  have z := odd h
  simp only [changeAt,List.count_append,List.count_cons] at q z
  cases b <;> simp at q z <;> omega

theorem index (l r : Bits) (b : Bool) (j : ℕ) :
    (changeAt l b r)[j]? ≠ (changeAt l (!b) r)[j]? ↔ j=l.length := by
  by_cases t : j<l.length
  · simp [changeAt,List.getElem?_append_left t,ne_of_lt t]
  · unfold changeAt
    rw [List.getElem?_append_right (le_of_not_gt t),List.getElem?_append_right (le_of_not_gt t)]
    by_cases eq : j=l.length
    · subst j;cases b <;> simp
    · obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show j-l.length≠0 by omega)
      rw [h];simp [eq]

theorem coordinate (l r : Bits) (b : Bool) (p : ℤ) :
    symbolAt (changeAt l b r) p≠symbolAt (changeAt l (!b) r) p ↔
      p=Int.ofNat (l.length+1) := by
  cases p with
  | negSucc m => exact iff_of_false (fun q => q rfl) (by nofun)
  | ofNat i =>
    cases i with
    | zero => exact iff_of_false (fun q => q rfl) (by intro h;cases h)
    | succ j =>
      have t : Int.ofNat (j+1)=Int.ofNat (l.length+1) ↔ j=l.length := by
        exact ⟨fun e => Nat.succ.inj (Int.ofNat.inj e),fun e => by rw [e]⟩
      rw [t,←index l r b j,symbolAt,symbolAt]
      generalize (changeAt l b r)[j]?=x
      generalize (changeAt l (!b) r)[j]?=y
      revert x y
      decide

theorem rival {x : Bits} (yes : x∈Circuit.closed) (i : ℕ) (le : i<x.length) :
    ∃ y : Bits, y.length=x.length ∧ y∉Circuit.closed ∧
      ∀ p, symbolAt x p≠symbolAt y p ↔ p=Int.ofNat (i+1) := by
  let l := x.take i
  let r := x.drop (i+1)
  let b := x[i]
  have len : l.length=i := by rw [show l=x.take i by rfl,List.length_take,min_eq_left le.le]
  have h : changeAt l b r=x := by
    unfold changeAt l b r
    rw [← List.drop_eq_getElem_cons le,List.take_append_drop]
  have good : changeAt l b r∈Circuit.closed := by rw [h];exact yes
  refine ⟨_,?_,single good,?_⟩
  · have q := congrArg List.length h
    simp only [changeAt,List.length_append,List.length_cons] at q ⊢
    exact q
  · intro p
    have q := coordinate l r b p
    rw [h,len] at q
    exact q

end
end Elevator.PublicParity
#print axioms Elevator.PublicParity.odd
#print axioms Elevator.PublicParity.rival
