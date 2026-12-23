import MiddleFinal
import TwinOnly

/-! Direct use of the other project's public elevator question.
The initial state, request list and quantifier bit are the only data
used below. Work with its existing 3-CNF, without changing a clause. -/
namespace KnotRoundTrip.Next.LiftAnswers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

def can (z : W) (b : Bool) (j : ℕ) : Prop :=
  (j=0 ∧ b=true) ∨ (j≠0 ∧ (mode z=true ∨ size z≤j-1 ∨ fits z (j-1) b true))
def high (z : W) (b : Bool) (n : ℕ) := (List.range n).map fun j => decide (can z b j)

theorem length (z : W) (b : Bool) (n : ℕ) : (high z b n).length=n := by simp [high]
theorem get {z : W} {b : Bool} {i n : ℕ} (l : i<n) :
    Assignment.get (high z b n) i=true ↔ can z b i := by
  simp [high,Assignment.get,l]

variable {z w : W}
def base (w : W) := Assignment.get w 0
def up (z w : W) := high z (base w) w.length

theorem head (z w : W) : Assignment.get (up z w) 0=base w := by
  cases w with
  | nil => rfl
  | cons a w =>
    apply Bool.eq_iff_iff.mpr
    rw [up,get (by simp)]
    simp [can]

theorem validAt (p : CNF.eval w (expand z)=true) {i : ℕ} (l : i<size z) :
    fits z i (base w) (Assignment.get w (index z i)) := by
  obtain ⟨a,c⟩ := ((formula z w).mp p).2 i l
  exact ⟨a,fun m => by rw [index,ite_eq_left m];rfl,c⟩

theorem dominates (p : CNF.eval w (expand z)=true) (i : ℕ) (h : Assignment.get w i=true) :
    Assignment.get (up z w) i=true := by
  have len : i<w.length := by
    by_contra! l;exact Bool.false_ne_true ((Assignment.get_of_length_le l).symm.trans h)
  cases i with
  | zero => rw [head];exact h
  | succ i =>
    apply (get len).mpr
    refine .inr ⟨Nat.succ_ne_zero _,?_⟩
    by_cases m : mode z=true
    · exact .inl m
    right
    by_cases r : i<size z
    · have v := validAt p r
      rw [index,ite_eq_right m,h] at v
      exact .inr v
    exact .inl (le_of_not_gt r)

theorem admissible (p : CNF.eval w (expand z)=true) :
    CNF.eval (up z w) (expand z)=true := by
  rw [formula,head]
  refine ⟨((formula z w).mp p).1,?_⟩
  intro i l
  suffices ok : fits z i (base w) (Assignment.get (up z w) (index z i)) from
    ⟨ok.1,ok.2.2⟩
  have original := validAt p l
  by_cases same : mode z=true
  · rw [index,ite_eq_left same,head]
    rw [index,ite_eq_left same] at original
    exact original
  rw [index,ite_eq_right same] at original ⊢
  by_cases bound : i+1<w.length
  · by_cases e : Assignment.get (up z w) (i+1)=true
    · rw [e]
      have m := (get bound).mp e
      change can z (base w) (i+1) at m
      simpa [can,same,not_le_of_gt l] using m
    have a : Assignment.get w (i+1)≠true := fun m => e (dominates p _ m)
    rw [Bool.eq_false_iff.mpr a] at original
    rw [Bool.eq_false_iff.mpr e];exact original
  have u : (up z w).length=w.length := length _ _ _
  rw [Assignment.get_of_length_le (le_of_not_gt bound)] at original
  rw [Assignment.get_of_length_le (by rw [u];exact le_of_not_gt bound)]
  exact original

theorem improves (p : ThreeSAT.Witness (rightBoard z) w) :
    ThreeSAT.Witness (rightBoard z) (up z w) ∧
    ∀ i, Assignment.get w i=true → Assignment.get (up z w) i=true := by
  obtain ⟨φ,e,l,v⟩ := p.1
  have r : expand z=φ := CNF.encode_injective e;subst φ
  exact ⟨⟨⟨_,rfl,by rw [up,length];exact l,admissible v⟩,p.2⟩,dominates v⟩

end
end KnotRoundTrip.Next.LiftAnswers
