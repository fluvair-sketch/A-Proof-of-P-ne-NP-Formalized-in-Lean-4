import VolumeConclusion

/-! A global information coordinate. At one cut the unresolved
capacity is the least r with at most 2^r remaining histories. Reducing
this capacity by several units in one step does not create extra time
steps. The endpoint and the accounting of all changes are exact. -/
namespace Elevator.Volume
open Finset KnotRoundTrip.Next Wall Elevator.History
open scoped Classical
noncomputable section
variable {k : ℕ} (D : Tester) (u : Inside.Data k)

def unknown (i : Fin (Inside.cuts k)) (t : ℕ) := Nat.size (leftCount D u i t-1)
def resolved (i : Fin (Inside.cuts k)) (t : ℕ) := k^3-unknown D u i t
def progress (t : ℕ) := ∑ i, resolved D u i t
def gain (t : ℕ) := progress D u (t+1)-progress D u t

theorem scale (i : Fin (Inside.cuts k)) (t r : ℕ) :
    unknown D u i t ≤ r ↔ leftCount D u i t ≤ 2^r := by
  rw [unknown,Nat.size_le]
  have p := Nat.two_pow_pos r
  omega

theorem ceiling (i : Fin (Inside.cuts k)) (t : ℕ) :
    unknown D u i t ≤ k^3 := by
  rw [scale]
  exact (monotone D u i (Nat.zero_le t)).trans_eq (endpoints D u i).1

theorem grows (i : Fin (Inside.cuts k)) : Monotone (resolved D u i) := by
  intro a b le
  have z : unknown D u i b≤unknown D u i a :=
    Nat.size_le_size (Nat.sub_le_sub_right (monotone D u i le) _)
  unfold resolved
  omega

theorem increasing : Monotone (progress D u) :=
  fun _ _ ab => sum_le_sum (fun i _ => grows D u i ab)

theorem beginning : progress D u 0=0 := by
  apply sum_eq_zero
  intro i _
  have lo : k^3≤unknown D u i 0 := by
    by_contra! l
    have e := (scale D u i 0 _).mp (le_refl _)
    rw [(endpoints D u i).1] at e
    exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) l)) e
  exact Nat.sub_eq_zero_of_le lo

theorem complete : progress D u (D.time k u)=64*k^7 := by
  have a (i : Fin (Inside.cuts k)) : resolved D u i (D.time k u)=k^3 := by
    have zero := (scale D u i (D.time k u) 0).mpr (by rw [(endpoints D u i).2,pow_zero])
    rw [resolved,Nat.eq_zero_of_le_zero zero,Nat.sub_zero]
  unfold progress
  simp_rw [a]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Inside.cuts]
  ring

theorem ledger (t : ℕ) :
    ∑ j ∈ range t, gain D u j = progress D u t := by
  induction t with
  | zero => simp [beginning]
  | succ t ih =>
    rw [sum_range_succ,ih,gain,Nat.add_sub_of_le (increasing D u (Nat.le_succ t))]

theorem exact_gain :
    ∑ j ∈ range (D.time k u), gain D u j = 64*k^7 := (ledger D u _).trans (complete D u)

theorem physical_ceiling (t : ℕ) (time : t≤D.time k u) :
    progress D u t ≤ 64*k^7 := (increasing D u time).trans_eq (complete D u)

theorem local_payment (a : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s)
    (i : Fin (Inside.cuts k)) {t : ℕ} (time : t≤D.time k u) :
    resolved D u i t ≤ due D u i s t + (loss k-1) := by
  have p := expense D u i a prof time ((scale D u i t _).mp (le_refl _))
  unfold target at p
  unfold resolved
  omega

theorem envelope (a : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s)
    {t : ℕ} (time : t≤D.time k u) :
    progress D u t ≤ spent D u s t + Inside.cuts k*(loss k-1) := by
  have q := sum_le_sum (s:=univ) fun i _ => local_payment D u a prof i time
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
  exact q.trans (Nat.add_le_add_right (no_reuse D u s t) _)

end
end Elevator.Volume
#print axioms Elevator.Volume.exact_gain
#print axioms Elevator.Volume.envelope
