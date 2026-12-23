import VolumeCost

/-!
An algorithm-independent stopping rule. The final spatial cut may
depend on the history. All other cuts have already reached the same
volume threshold. There is a unique actual step and unique final cut.
-/
namespace Elevator.Volume
open Finset KnotRoundTrip.Next Wall Elevator.History
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {k : ℕ} (D : Tester) (u : Inside.Data k)

def allBelow (r t : ℕ) := ∀ i, leftCount D u i t ≤ r
def reaches (r j : ℕ) := j<D.time k u ∧ ¬allBelow D u r j ∧ allBelow D u r (j+1)
def lastAt (r j : ℕ) (i : Fin (Inside.cuts k)) :=
  layer D u i r j ∧ allBelow D u r (j+1)

theorem later {r t v : ℕ} (h : allBelow D u r t) (le : t≤v) :
    allBelow D u r v := fun i => (monotone D u i le).trans (h i)

theorem horizon (pos : 0<k) (r : ℕ) (lo : 1≤r) (hi : r<2^(k^3)) :
    ∃! j, reaches D u r j := by
  have many : 0<Inside.cuts k := Nat.mul_pos (by decide) (Nat.pow_pos pos)
  have start : ¬allBelow D u r 0 :=
    fun h => (not_le.mpr hi) ((endpoints D u ⟨0,many⟩).1.symm.trans_le (h _))
  have stop : allBelow D u r (D.time k u) := fun i => (endpoints D u i).2.trans_le lo
  have done : ∃ m, allBelow D u r m := ⟨_,stop⟩
  let m := Nat.find done
  have h : allBelow D u r m := Nat.find_spec done
  have bound : m≤D.time k u := Nat.find_min' done stop
  have ne : m≠0 := by intro e;rw [e] at h;exact start h
  let j := m-1
  have eq : m=j+1 := by unfold j;omega
  refine ⟨j,⟨by omega,?_,by rwa [←eq]⟩,?_⟩
  · intro e
    have q : m≤j := Nat.find_min' done e
    omega
  · rintro p ⟨_,no,yes⟩
    have a : m≤p+1 := Nat.find_min' done yes
    have b : p<m := lt_of_not_ge (fun z => no (later D u h z))
    omega

theorem last_one {r j : ℕ} (h : reaches D u r j) : ∃! i, lastAt D u r j i := by
  have no := h.2.1
  unfold allBelow at no
  push Not at no
  obtain ⟨i,v⟩ := no
  have a : layer D u i r j := ⟨h.1,v,h.2.2 i⟩
  refine ⟨i,⟨a,h.2.2⟩,fun l p => ?_⟩
  exact Wall.once k (Tape.unique (charge D u l p.1).1 (charge D u i a).1)

def spent (s : ℕ → ℕ) (t : ℕ) := ∑ j ∈ range t,
    if ∃ i, active D u i j then price D.tm (s j) else 0

theorem no_reuse (s : ℕ → ℕ) (t : ℕ) :
    (∑ i, due D u i s t) ≤ spent D u s t := by
  unfold due spent
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ i, active D u i j
  · rw [ite_eq_left h]
    exact at_most_one (D.P k) _ (Wall.once k) (history (D.P k) (D.time k))
      ((D.P k).start (Wall.input u u)) j _
  · push Not at h
    simp [h]

theorem actual (s : ℕ → ℕ) (t : ℕ) :
    spent D u s t ≤ (Multiple.constant D.tm+1)*∑ j ∈ range t, (s j+1) := by
  rw [spent,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  split
  · exact History.linear _ _
  · exact Nat.zero_le _

/-- The same step may remove many alternatives. A bit threshold is
never multiplied by the number of such alternative inputs. -/
theorem by_deadline (a : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s)
    {r t : ℕ} (time : t≤D.time k u) (below : allBelow D u (2^r) t) :
    Inside.cuts k*(target k+1-r) ≤ spent D u s t := by
  have each (i : Fin (Inside.cuts k)) : target k+1-r ≤ due D u i s t := by
    have bound := expense D u i a prof time (below i)
    omega
  have q := sum_le_sum (s:=univ) fun i _ => each i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
  exact q.trans (no_reuse D u s t)

theorem prefix_bound (a : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s)
    {r j : ℕ} (step : reaches D u (2^r) j) :
    Inside.cuts k*(target k+1-r) ≤ spent D u s (j+1) ∧
    spent D u s (j+1) ≤ (Multiple.constant D.tm+1)*∑ l ∈ range (j+1), (s l+1) :=
  ⟨by_deadline D u a prof step.1 step.2.2, actual D u s _⟩

end
end Elevator.Volume
#print axioms Elevator.Volume.horizon
#print axioms Elevator.Volume.last_one
#print axioms Elevator.Volume.prefix_bound
