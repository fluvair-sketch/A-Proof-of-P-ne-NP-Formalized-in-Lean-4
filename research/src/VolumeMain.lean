import VolumeFourth

/-!
Uniform horizontal information barrier. The public board sequence
comes first. The paid prefix ends at a threshold fixed without any
choice of program. A bound on later space is not required. -/
namespace Elevator.Volume
open Complexity Finset KnotRoundTrip.Next Wall Elevator.History
open scoped Classical
noncomputable section
variable {n k : ℕ} {M : TM n} {u : Inside.Data k} {T : ℕ → ℕ}

def Fourth (M : TM n) (D : Tester) (u : Inside.Data k) :=
  (∀ t, Horizontal.stopped M (Wall.input u u) t ↔ t=D.time k u) ∧
  (∑ j ∈ range (D.time k u), gain D u j)=64*k^7 ∧
  (∀ t≤D.time k u, ∀ s, Profile M (Wall.input u u) t s →
    progress D u t ≤ spent D u s t + Inside.cuts k*(loss k-1) ∧
    spent D u s t ≤ (Multiple.constant M+1)*∑ j ∈ range t, (s j+1)) ∧
  ∀ d<64*k^7, ∃! j, crosses D u d j ∧ (∃! i, changes D u j i) ∧
    (∃ i, changes D u j i ∧ active D u i j ∧
      ∃ v, v∈pool D u i j ∧ v∉pool D u i (j+1) ∧ Contrary u v) ∧
    ∀ s, Profile M (Wall.input u u) (j+1) s →
      d+1 ≤ (Multiple.constant M+1)*(∑ l ∈ range (j+1), (s l+1)) + Inside.cuts k*(loss k-1)

theorem only_prefix (h : M.DecidesInTime Circuit.closed T) (D : Tester) (u : Inside.Data k)
    (t : ℕ) (s : ℕ → ℕ) (p : Profile M (Wall.input u u) t s) :
    ∃ w, Profile M (Wall.input u u) (D.time k u) w ∧ spent D u s t=spent D u w t := by
  let z := T (Wall.input u u).length
  have whole : Uses M (Wall.input u u) z := by
    intro c r
    have a := (TM.decidesInTimeSpace_of_decidesInTime h).1 _ c r
    exact ⟨a.1.1,a.2⟩
  let w := fun j => if j<t then s j else z
  refine ⟨w,?_,?_⟩
  · intro j a c r
    by_cases e : j<t
    · rw [show w j=s j from ite_eq_left e]
      exact p j e c r
    · rw [show w j=z from ite_eq_right e]
      exact History.available whole (TM.reaches_of_reachesIn r)
  · unfold spent
    exact sum_congr rfl fun j l => by rw [show w j=s j from ite_eq_left (mem_range.mp l)]

theorem full (h : M.DecidesInTime Circuit.closed T)
    (always : Always (canonical (indexFor h)) u) (pos : 0<k) :
    Fourth M (canonical (indexFor h)) u := by
  let D := canonical (indexFor h)
  have eq : Multiple.constant D.tm=Multiple.constant M := unchanged_constant M
  have timing := (derive h always pos).1
  have budget (t : ℕ) (le : t≤D.time k u) (s : ℕ → ℕ) (p : Profile M (Wall.input u u) t s) :
      progress D u t ≤ spent D u s t + Inside.cuts k*(loss k-1) ∧
      spent D u s t ≤ (Multiple.constant M+1)*∑ j ∈ range t, (s j+1) := by
    obtain ⟨w,a,e⟩ := only_prefix h D u t s p
    have z : Profile D.tm (Wall.input u u) (D.time k u) w :=
      unchanged_space ((timing _).mpr rfl) a
    refine ⟨by rw [e];exact envelope D u always z le,?_⟩
    rw [←eq];exact actual D u s t
  refine ⟨timing,exact_gain D u,budget,fun d small => ?_⟩
  obtain ⟨j,q,unique⟩ := present D u small
  refine ⟨j,⟨q,site D u q,gate D u q,fun s p => ?_⟩,fun b v => unique b v.1⟩
  obtain ⟨past,cost⟩ := budget (j+1) q.1 s p
  exact le_trans q.2.2 (past.trans (Nat.add_le_add_right cost _))

theorem main :
    ∃ x : ∀ k, Inside.Data k, (∀ k, Wall.input (x k) (x k)∈Circuit.closed) ∧
      ∀ n (M : TM n), Correct M Circuit.closed →
        ∃ (T : ℕ → ℕ) (h : M.DecidesInTime Circuit.closed T) (K : ℕ),
        ∀ k≥K, let D := canonical (indexFor h); Fourth M D (x k) ∧ AllLayers M D (x k) ∧ Required M (x k) := by
  obtain ⟨x,p⟩ := all_machines
  refine ⟨x,fun _ => (Wall.language _ _).mpr rfl,fun n M ok => ?_⟩
  obtain ⟨_,h⟩ := clock ok
  obtain ⟨K,q⟩ := p (indexFor h)
  refine ⟨_,h,K,fun k b => ?_⟩
  obtain ⟨big,a⟩ := q k b
  exact ⟨full h a (by omega),derive h a (by omega),History.transfer h (long _ _ big a) (by omega)⟩

end
end Elevator.Volume
#print axioms Elevator.Volume.full
#print axioms Elevator.Volume.main
