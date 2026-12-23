import HistoryFlow
import HistorySpace
import HistoryLower

/-! A time-dependent charge on a single run. The workspace used by
other inputs of the same length does not appear in the conclusion. -/
namespace Elevator.History
open Complexity Finset KnotRoundTrip.Next Wall
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {n k t : ℕ} {M : TM n} {x : List Bool}

theorem earlier_cfg {c d : Cfg n M.Q} (h : M.reachesIn t c d) {a : ℕ} (p : a≤t) :
    ∃ z, M.reachesIn a c z := by
  induction a generalizing t c with
  | zero => exact ⟨_,.zero⟩
  | succ a ih =>
    cases h with
    | zero => omega
    | step g rest =>
      obtain ⟨z,hz⟩ := ih rest (Nat.le_of_succ_le_succ p)
      exact ⟨z,.step g hz⟩

def Profile (M : TM n) (x : List Bool) (t : ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ j<t, ∀ c, M.reachesIn (j+1) (M.initCfg x) c → Resident c (s j)

theorem constant_profile {a : ℕ} (h : Uses M x a) (t : ℕ) :
    Profile M x t (fun _ => a) :=
  fun _ _ _ r => available h (TM.reaches_of_reachesIn r)

variable (D : Tester) (u : Inside.Data k)

def active (i : Fin (Inside.cuts k)) (j : ℕ) :=
  Horizontal.Frontier.split (D.P k) (wall k i) (history (D.P k) (D.time k) i)
    ((D.P k).start (Wall.input u u)) j

def fees (j : ℕ) :=
  (word D.tm (D.S (N k)) (orbit (D.P k).next (j+1) ((D.P k).start (Wall.input u u))).control).length

theorem exact_cut (i : Fin (Inside.cuts k)) :
    (binary D i u).length =
      ∑ j ∈ range (D.time k u), if active D u i j then fees D u j else 0 := by
  have h := per_cut (P:=D.P k) (word D.tm (D.S (N k)))
    (history (D.P k) (D.time k) i) (wall k i) ((D.P k).start (Wall.input u u)) (D.time k u)
  refine h.trans (sum_congr rfl fun j _ => ?_)
  simp only [fees,active,orbit_add (D.P k).next j 1] <;> rfl

theorem prices {s : ℕ → ℕ} (ok : Profile D.tm (Wall.input u u) (D.time k u) s)
    {j : ℕ} (lt : j<D.time k u) : fees D u j ≤ price D.tm (s j) := by
  obtain ⟨endCfg,run,_⟩ := (D.physical k u _).mpr rfl
  obtain ⟨c,r⟩ := earlier_cfg run (Nat.succ_le_of_lt lt)
  have bound : ∀ w, D.tm.reaches (D.tm.initCfg (Wall.input u u)) w →
      w.WithinDecisionSpace (Wall.input u u).length (D.S (N k)) := by
    rw [←dimension u u];exact D.exact.1 _
  have eq := (Multiple.aligned bound .refl (Multiple.initial _ _ _) r).control
  unfold fees Tester.P
  rw [eq]
  exact cheap (M:=D.tm) (ok j lt c r) _

theorem support (i : Fin (Inside.cuts k)) {s : ℕ → ℕ}
    (ok : Profile D.tm (Wall.input u u) (D.time k u) s) :
    (binary D i u).length ≤ ∑ j ∈ range (D.time k u),
      if active D u i j then price D.tm (s j) else 0 := by
  rw [exact_cut]
  apply sum_le_sum
  intro j hj
  split
  · exact prices D u ok (mem_range.mp hj)
  · exact le_rfl

theorem useful_only (long : Long D u) (pos : 0<k) {s : ℕ → ℕ}
    (ok : Profile D.tm (Wall.input u u) (D.time k u) s) :
    32*k^7 < ∑ j ∈ range (D.time k u),
      if ∃ i, active D u i j then price D.tm (s j) else 0 := by
  have t := (many D long pos).trans_le
    (sum_le_sum (s:=univ) fun i _ => support D u i ok)
  rw [sum_comm] at t
  apply t.trans_le
  apply sum_le_sum
  intro j _
  by_cases h : ∃ i, active D u i j
  · rw [ite_eq_left h]
    exact at_most_one (D.P k) _ (Wall.once k) (history (D.P k) (D.time k))
      ((D.P k).start (Wall.input u u)) j _
  · push Not at h
    simp [h]

theorem area (long : Long D u) (pos : 0<k) {s : ℕ → ℕ}
    (ok : Profile D.tm (Wall.input u u) (D.time k u) s) :
    32*k^7 < (Multiple.constant D.tm+1)*∑ j ∈ range (D.time k u), (s j+1) := by
  have p := all_cuts (P:=D.P k) (word D.tm (D.S (N k))) _ (Wall.once k)
    (history (D.P k) (D.time k)) ((D.P k).start (Wall.input u u)) (D.time k u)
  have h : 32*k^7 < ∑ j ∈ range (D.time k u), fees D u j := (many D long pos).trans_le p
  rw [Finset.mul_sum]
  exact h.trans_le (sum_le_sum fun _ hj => (prices D u ok (mem_range.mp hj)).trans (linear _ _))

theorem local_bound (long : Long D u) (pos : 0<k) {s j : ℕ}
    (halt : Horizontal.stopped D.tm (Wall.input u u) j) (h : Uses D.tm (Wall.input u u) s) :
    32*k^7 < (Multiple.constant D.tm+1)*(j*(s+1)) := by
  rw [(D.physical k u _).mp halt]
  have p := area D u long pos (constant_profile h _)
  rwa [sum_const,card_range,smul_eq_mul] at p

end
end Elevator.History
#print axioms Elevator.History.exact_cut
#print axioms Elevator.History.useful_only
#print axioms Elevator.History.area
#print axioms Elevator.History.local_bound
