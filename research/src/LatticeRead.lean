import LatticeMiddle

/-! Each initial writable address sees at most one free suffix digit. Each input cell of the actual long tape has a single threshold, because its padding consists of zeros and the next cell is blank. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

open Elevator.Third (tape)
variable {X : Face m}
def sheet (a : Word) (u : Digits m) := a++(List.ofFn u++[true])

theorem one_digit (a : Word) (u : Digits m) (i : ℕ) :
    ∃ D : Finset (Fin m), D.card≤1 ∧ ∀ v : Digits m, (∀ j∈D, v j=u j) →
      tape (sheet a v) i=tape (sheet a u) i := by
  cases i with
  | zero => exact ⟨∅,by simp,fun _ _ => rfl⟩
  | succ i =>
    have reads (v : Digits m) (g : (sheet a v)[i]?=(sheet a u)[i]?) :
        tape (sheet a v) (i+1)=tape (sheet a u) (i+1) := by
      rw [tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,g]
    by_cases l : i < a.length
    · refine ⟨∅,by simp,fun v _ => reads v ?_⟩
      simp only [sheet,List.getElem?_append_left l]
    let k := i-a.length
    by_cases t : k<m
    · let j : Fin m := ⟨k,t⟩
      refine ⟨{j},by simp,fun v h => reads v ?_⟩
      have e := h _ (Finset.mem_singleton_self j)
      simp only [sheet,List.getElem?_append_right (le_of_not_gt l)]
      change (List.ofFn v++[true])[k]?=(List.ofFn u++[true])[k]?
      change v ⟨k,t⟩=u ⟨k,t⟩ at e
      rw [List.getElem?_append_left (show k < (List.ofFn v).length by simpa using t),
        List.getElem?_append_left (show k < (List.ofFn u).length by simpa using t)]
      simp [t,e]
    refine ⟨∅,by simp,fun v _ => reads v ?_⟩
    simp only [sheet,List.getElem?_append_right (le_of_not_gt l)]
    change (List.ofFn v++[true])[k]?=(List.ofFn u++[true])[k]?
    rw [List.getElem?_append_right (by simp [le_of_not_gt t] : (List.ofFn v).length≤k),
      List.getElem?_append_right (by simp [le_of_not_gt t] : (List.ofFn u).length≤k)]
    simp

def padding (a : Word) (d : ℕ) := a++List.replicate d false
theorem threshold (a : Word) (i k l : ℕ)
    (r : i≤a.length+k ↔ i≤a.length+l) :
    tape (padding a k) i=tape (padding a l) i := by
  cases i with
  | zero => rfl
  | succ i =>
    have e : (padding a k)[i]?=(padding a l)[i]? := by
      by_cases p : i < a.length
      · simp only [padding,List.getElem?_append_left p]
      simp only [padding,List.getElem?_append_right (le_of_not_gt p),List.getElem?_replicate]
      split_ifs <;> first | rfl | omega
    rw [tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,e]

def pad (a : Word) (u : Digits m) := value (List.ofFn u)-a.length
theorem threshold_region (a : Word) (h : Midpoint X u) (i : ℕ) :
    ∃ Y, within Y X ∧ Y.pins.card≤X.pins.card+1 ∧
      ∀ v, live Y v → tape (padding a (pad a v)) i=tape (padding a (pad a u)) i := by
  obtain ⟨_,⟨A,t,c,x⟩,⟨B,w,g,y⟩⟩ := h
  by_cases k : i≤a.length+pad a u
  · refine ⟨B,w,g,fun v z => threshold _ _ _ _ ?_⟩
    have l := y v z
    unfold pad at *
    omega
  refine ⟨A,t,c,fun v z => threshold _ _ _ _ ?_⟩
  have l := x v z
  unfold pad at *
  omega

end Cube

end
end KnotRoundTrip.Next.OwnerRows
