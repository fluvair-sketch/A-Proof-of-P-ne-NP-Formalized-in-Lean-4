import CutMachine

/-! A genuine cut in computation histories at one information rank.
Different executions enter it at different times. The next symbol
on that exact transition eliminates a second feasible history.
The definition accepts any actual one-head trace family. -/
namespace Elevator.Horizontal.Frontier
open KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {A : Type} (P : OneHead) (c : ℤ) (f : A → Trace P.states) (x : P.Config)

def level (j : ℕ) := useful f (Tape.trail P c j x)
def split (j : ℕ) := Tape.passes P (orbit P.next j x) c ∧ forkAt f (Tape.trail P c j x)
def layer (r j : ℕ) := level P c f x j=r ∧ split P c f x j

theorem increment (j : ℕ) :
    level P c f x (j+1)=level P c f x j + if split P c f x j then 1 else 0 := by
  rw [level,level,concat,split]
  simp only [Tape.trail,Tape.passes]
  split
  · rename_i e;simp [e]
  · rename_i ne;simp [ne,payment]

theorem monotone : Monotone (level P c f x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [increment];exact Nat.le_add_right _ _

theorem horizontal (t r : ℕ) (paid : r < level P c f x t) :
    ∃! j, j<t ∧ layer P c f x r j := by
  have existsLater : ∃ j, r<level P c f x j := ⟨t,paid⟩
  let k := Nat.find existsLater
  have upper : k≤t := Nat.find_min' existsLater paid
  have gt : r<level P c f x k := Nat.find_spec existsLater
  have pos : 0<k := by
    by_contra! none
    rw [show k=0 by omega] at gt
    exact Nat.not_lt_zero r gt
  let j := k-1
  have eq : k=j+1 := by unfold j;omega
  have pre : level P c f x j≤r := by
    by_contra! hi
    have base : k≤j := Nat.find_min' existsLater hi
    omega
  rw [eq,increment] at gt
  have a : split P c f x j := by
    by_contra nope
    rw [ite_eq_right nope] at gt;omega
  rw [ite_eq_left a] at gt
  refine ⟨j,⟨by omega,by omega,a⟩,?_⟩
  rintro i ⟨_,same,real⟩
  have p : r<level P c f x (i+1) := by rw [increment,same,ite_eq_left real];omega
  have low : k ≤ i+1 := Nat.find_min' existsLater p
  by_contra ne
  have more := monotone P c f x (show k ≤ i by omega)
  rw [eq,increment,ite_eq_left a] at more
  omega

theorem distinguishes {u : A} {r j t : ℕ} (e : f u=Tape.trail P c t x)
    (ok : Inside.Coding.independent f) (cut : layer P c f x r j) (before : j<t) :
    Tape.passes P (orbit P.next j x) c ∧ ∃ v, v≠u ∧
    Tape.trail P c j x <+: f v ∧ ¬Tape.trail P c (j+1) x <+: f v := by
  obtain ⟨_,pass,fork⟩ := cut
  have right : (Tape.trail P c (j+1) x) <+: f u := by
    rw [e];exact earlier _ _ _ before
  have extend : Tape.trail P c (j+1) x =
      Tape.trail P c j x ++ [(P.next (orbit P.next j x)).control] := by
    rw [concat]
    unfold Tape.passes at pass
    simp [Tape.trail,pass]
  rw [extend] at right ⊢
  obtain ⟨v,p,q⟩ := (removes _ ok _ _ _ right).mp fork
  exact ⟨pass,v,fun same => q (same.symm ▸ right),p,q⟩

end
end Elevator.Horizontal.Frontier
#print axioms Elevator.Horizontal.Frontier.horizontal
#print axioms Elevator.Horizontal.Frontier.distinguishes
