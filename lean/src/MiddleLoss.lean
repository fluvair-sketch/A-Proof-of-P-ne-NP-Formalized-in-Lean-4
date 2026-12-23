import MiddleGap

/-! How much right-arm disagreement is unavoidable for an arbitrary
visible list? With both directions available, the optimum shared
choice loses exactly the minority of the 00 and 11 rows. -/
namespace Elevator.Middle
open Complexity
open scoped Classical
noncomputable section

def times (l r : W) (a : Slot) :=
  ((Finset.range l.length).filter fun i => request l r i=a).card
def loss (l r x : W) :=
  ((Finset.range l.length).filter fun i => request l r i∉compatible both x).card
def best (l r : W) := min (times l r (false,false)) (times l r (true,true))

theorem value {x : W} (ok : acceptsLeft both x) (l r : W) :
    loss l r x=times l r (lost (phase x)) := by
  simp only [loss,align ok,Finset.mem_erase,Finset.mem_univ,and_true,not_ne_iff,times]

theorem exact_minimum (l r : W) :
    (∀ x, acceptsLeft both x → best l r ≤ loss l r x) ∧
    ∃ x, acceptsLeft both x ∧ loss l r x=best l r := by
  constructor
  · intro x ok
    rw [value ok]
    cases phase x
    · exact min_le_right _ _
    · exact min_le_left _ _
  · by_cases small : times l r (false,false) ≤ times l r (true,true)
    · have ok : acceptsLeft both [true] := lwrite rfl
      exact ⟨_,ok,(value ok _ _).trans (min_eq_left small).symm⟩
    · have ok : acceptsLeft both [false] := lwrite rfl
      exact ⟨_,ok,(value ok _ _).trans (min_eq_right (le_of_not_ge small)).symm⟩

theorem nonzero (l r : W) :
    0 < best l r ↔ asks (question both false l r) ∧ ¬asks (question both true l r) := by
  have live (a : Slot) : 0 < times l r a ↔ mentioned l r a := by
    simp only [times,Finset.card_pos,Finset.Nonempty,Finset.mem_filter,
      Finset.mem_range,mentioned]
  rw [obstruction,and_iff_right rfl,best,lt_min_iff,live,live]

theorem arbitrary (n : ℕ) :
    ∃ l : W, l.length=2*n ∧ best l l=n ∧ asks (question both false l l) := by
  let l := List.replicate n false ++ List.replicate n true
  have size : l.length=2*n := by simp [l,two_mul]
  have zero (i : ℕ) (a : i<n) : request l l i=(false,false) := by
    simp [request,read,l,List.getElem?_append_left (by simpa using a : i<(List.replicate n false).length),
      a]
  have one (i : ℕ) (a : n ≤ i) (b : i<2*n) : request l l i=(true,true) := by
    have lt : i-n<n := by omega
    simp [request,read,l,List.getElem?_append_right (by simpa using a : (List.replicate n false).length ≤ i),
      lt]
  have first : ((Finset.range l.length).filter fun i => request l l i=(false,false))=Finset.range n := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,size]
    constructor
    · rintro ⟨b,e⟩
      by_contra! hi
      rw [one _ hi b] at e
      contradiction
    · exact fun p => ⟨by omega,zero _ p⟩
  have second : ((Finset.range l.length).filter fun i => request l l i=(true,true)) =
      (Finset.range l.length) \ Finset.range n := by
    ext i
    rw [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_range,Finset.mem_range,size]
    refine and_congr_right fun h => ⟨fun e small => ?_,fun a => one _ (le_of_not_gt a) h⟩
    rw [zero _ small] at e
    contradiction
  have sub : Finset.range n ⊆ Finset.range l.length :=
    Finset.range_mono (by omega)
  refine ⟨l,size,?_,(per_row _ _ _).mpr ⟨⟨false,rfl⟩,fun _ _ => free _⟩⟩
  unfold best times
  rw [first,second,Finset.card_sdiff_of_subset sub,Finset.card_range,Finset.card_range,size]
  omega

end
end Elevator.Middle
#print axioms Elevator.Middle.exact_minimum
#print axioms Elevator.Middle.nonzero
#print axioms Elevator.Middle.arbitrary
