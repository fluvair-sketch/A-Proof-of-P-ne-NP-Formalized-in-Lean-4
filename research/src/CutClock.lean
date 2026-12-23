import CutTape

/-!
Run the horizontal counter on physical prefixes of the computation,
not on a postulated traversal. A tick counts precisely when the real
head crosses a declared boundary AND its new state excludes at
least one remaining diagonal history. Repeated forced states cost
zero in this counter, though they still take ordinary time.
-/
namespace Elevator.Horizontal
open Complexity Finset KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem concat (P : OneHead) (c : ℤ) (x : P.Config) (t q : ℕ) :
    Tape.trail P c (t+q) x =
      Tape.trail P c t x ++ Tape.trail P c q (orbit P.next t x) := by
  induction t generalizing x with
  | zero => simp [Tape.trail,orbit]
  | succ t ih =>
    rw [Nat.succ_add,orbit]
    simp only [Tape.trail,ih]
    split <;> rfl

theorem earlier (P : OneHead) (c : ℤ) (x : P.Config) {k t : ℕ} (le : k≤t) :
    Tape.trail P c k x <+: Tape.trail P c t x := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [concat];exact List.prefix_append _ _

variable (P : OneHead) (h : Bits) (t : Data n → ℕ)
def location (u : Data n) (j : ℕ) := orbit P.next j (P.start (print h u u))
def partialLog (u : Data n) (i : Fin (count n)) (j : ℕ) :=
  Tape.trail P (cut h n i) j (P.start (print h u u))
def event (u : Data n) (i : Fin (count n)) (j : ℕ) :=
  Tape.passes P (location P h u j) (cut h n i) ∧
    forkAt (record P h t i) (partialLog P h u i j)
def news (u : Data n) (j : ℕ) := ∃ i, event P h t u i j
def height (u : Data n) (j : ℕ) :=
  ∑ i, useful (record P h t i) (partialLog P h u i j)
def price (u : Data n) := height P h t u (t u)
def barrier (r : ℕ) (u : Data n) (j : ℕ) :=
  j<t u ∧ height P h t u j=r ∧ news P h t u j

theorem one_more (u : Data n) (i : Fin (count n)) (j : ℕ) :
    partialLog P h u i (j+1) = partialLog P h u i j ++
      if Tape.passes P (location P h u j) (cut h n i) then
        [(P.next (location P h u j)).control] else [] := by
  unfold partialLog location
  rw [concat]
  simp only [Tape.trail,Tape.passes]
  split <;> simp_all

theorem actual (u : Data n) (i : Fin (count n)) (j : ℕ) :
    useful (record P h t i) (partialLog P h u i (j+1)) =
      useful (record P h t i) (partialLog P h u i j) +
      if event P h t u i j then 1 else 0 := by
  rw [one_more,event]
  by_cases e : Tape.passes P (location P h u j) (cut h n i)
  · rw [ite_eq_left e,and_iff_right e,payment]
  · simp [e]

theorem unique_event {u : Data n} {i k : Fin (count n)} {j : ℕ}
    (a : event P h t u i j) (b : event P h t u k j) : i=k :=
  injective h n (Tape.unique a.1 b.1)

theorem ticks (u : Data n) (j : ℕ) :
    height P h t u (j+1)=height P h t u j + if news P h t u j then 1 else 0 := by
  unfold height
  simp_rw [actual]
  rw [sum_add_distrib]
  apply congrArg (Nat.add _)
  by_cases a : news P h t u j
  · rw [ite_eq_left a]
    obtain ⟨k,e⟩ := a
    rw [sum_eq_single_of_mem k (mem_univ _),ite_eq_left e]
    exact fun i _ ne => ite_eq_right fun hit => ne (unique_event P h t hit e)
  · have zero (i) : ¬event P h t u i j := fun hit => a ⟨i,hit⟩
    simp [zero,a]

theorem start (u : Data n) : height P h t u 0=0 := by
  simp [height,partialLog,Tape.trail,useful,prune]

theorem monotone (u : Data n) : Monotone (height P h t u) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [ticks];exact Nat.le_add_right _ _

theorem bounded (u : Data n) : price P h t u ≤ t u := by
  apply le_trans _ (Tape.pay P (P.start (print h u u)) _ (injective h n) (t u))
  unfold price height useful partialLog
  exact sum_le_sum (fun i _ => short (record P h t i) [] _)

theorem hit (u : Data n) {r : ℕ} (cost : r < price P h t u) :
    ∃! j, barrier P h t r u j := by
  have e : ∃ j, r < height P h t u j := ⟨t u,cost⟩
  let k := Nat.find e
  have gt : r < height P h t u k := Nat.find_spec e
  have cap : k≤t u := Nat.find_min' e cost
  have pos : 0<k := by
    by_contra! bad
    rw [show k=0 by omega,start] at gt
    omega
  let j := k-1
  have eq : k=j+1 := by unfold j;omega
  have prev : height P h t u j≤r := by
    by_contra! more
    have high : k≤j := Nat.find_min' e more
    omega
  rw [eq,ticks] at gt
  have active : news P h t u j := by
    by_contra no;rw [ite_eq_right no] at gt;omega
  rw [ite_eq_left active] at gt
  have here : height P h t u j=r := by omega
  refine ⟨j,⟨by omega,here,active⟩,?_⟩
  rintro i ⟨_,same,p⟩
  have also : r < height P h t u (i+1) := by rw [ticks,same,ite_eq_left p];omega
  have low : k ≤ i+1 := Nat.find_min' e also
  by_contra ne
  have hi := monotone P h t u (show k ≤ i by omega)
  rw [eq,ticks,ite_eq_left active] at hi
  omega

theorem genuine (ok : Correct P h t) {u : Data n} {j r : ℕ} (a : barrier P h t r u j) :
    ∃ i, Tape.passes P (location P h u j) (cut h n i) ∧
      ∃ v, v≠u ∧ partialLog P h u i j <+: record P h t i v ∧
        ¬partialLog P h u i (j+1) <+: record P h t i v := by
  obtain ⟨time,_,i,pass,fork⟩ := a
  have incl : partialLog P h u i (j+1) <+: record P h t i u :=
    earlier _ _ _ time
  have branch := incl
  rw [one_more,ite_eq_left pass] at branch
  obtain ⟨v,p,q⟩ := (removes _ (independent ok i) _ _ _ branch).mp fork
  refine ⟨i,pass,v,?_,p,?_⟩
  · exact fun e => q (e.symm ▸ branch)
  · rw [one_more,ite_eq_left pass];exact q

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.ticks
#print axioms Elevator.Horizontal.hit
#print axioms Elevator.Horizontal.genuine
