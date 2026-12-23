import VolumeProgress

/-!
Fix a progress threshold before choosing a program. The last index,
the rival, the instant, and the order in which information is acquired
are outputs of the proof. A time step may carry several ranks.
-/
namespace Elevator.Volume
open Finset KnotRoundTrip.Next Wall Elevator.History
open scoped Classical
noncomputable section
variable {k : ℕ} (D : Tester) (u : Inside.Data k)

def crosses (d j : ℕ) := j<D.time k u ∧ progress D u j≤d ∧ d<progress D u (j+1)
def changes (j : ℕ) (i : Fin (Inside.cuts k)) := resolved D u i j < resolved D u i (j+1)

theorem present {d : ℕ} (small : d<64*k^7) : ∃! j, crosses D u d j := by
  have e : ∃ t, d<progress D u t := ⟨_,small.trans_eq (complete D u).symm⟩
  let m := Nat.find e
  have high : d<progress D u m := Nat.find_spec e
  have top : m≤D.time k u := Nat.find_min' e (small.trans_eq (complete D u).symm)
  have nz : m≠0 := by intro q;rw [q,beginning] at high;omega
  let j := m-1
  have eq : m=j+1 := by unfold j;omega
  refine ⟨j,⟨by omega,?_,by rwa [←eq]⟩,?_⟩
  · by_contra! lt
    have less : m≤j := Nat.find_min' e lt
    omega
  · rintro i ⟨_,a,b⟩
    have low : m ≤ i+1 := Nat.find_min' e b
    have up : i<m := lt_of_not_ge fun p => (not_le.mpr high) ((increasing D u p).trans a)
    omega

theorem lies {j : ℕ} {i : Fin (Inside.cuts k)} (lt : j<D.time k u) (z : changes D u j i) :
    layer D u i (2^unknown D u i (j+1)) j := by
  refine ⟨lt,?_,(scale D u i _ _).mp le_rfl⟩
  by_contra! h
  have q := (scale D u i _ _).mpr h
  unfold changes resolved at z
  omega

theorem site {d j : ℕ} (p : crosses D u d j) : ∃! i, changes D u j i := by
  have more : progress D u j < progress D u (j+1) := lt_of_le_of_lt p.2.1 p.2.2
  have e : ∃ i, changes D u j i := by
    by_contra! all
    exact (not_le.mpr more) (sum_le_sum fun i _ => le_of_not_gt (all i))
  obtain ⟨i,h⟩ := e
  refine ⟨i,h,fun l f => ?_⟩
  exact Wall.once k (Tape.unique (charge D u l (lies D u p.1 f)).1
    (charge D u i (lies D u p.1 h)).1)

theorem gate {d j : ℕ} (p : crosses D u d j) :
    ∃ i, changes D u j i ∧ active D u i j ∧
      ∃ v, v∈pool D u i j ∧ v∉pool D u i (j+1) ∧ Contrary u v := by
  obtain ⟨i,h⟩ := (site D u p).exists
  have a := lies D u p.1 h
  exact ⟨i,h,charge D u i a,removed a⟩

theorem at_time (a : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s)
    {d j : ℕ} (p : crosses D u d j) :
    d+1≤spent D u s (j+1) + Inside.cuts k*(loss k-1) :=
  le_trans p.2.2 (envelope D u a prof p.1)

end
end Elevator.Volume
#print axioms Elevator.Volume.present
#print axioms Elevator.Volume.gate
#print axioms Elevator.Volume.at_time
