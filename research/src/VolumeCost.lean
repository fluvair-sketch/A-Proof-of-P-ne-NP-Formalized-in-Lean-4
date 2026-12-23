import HistoryLayers
import HistoryUniform

/-! Prefix-by-prefix conversion. At all cuts and stopping times,
the remaining set times the number of possible paid binary strings
exceeds the original population up to a common polynomial factor. -/
namespace Elevator.Volume
open Finset KnotRoundTrip.Next Wall Elevator.History
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {k : ℕ} (D : Tester) (u : Inside.Data k) (i : Fin (Inside.cuts k))

def due (s : ℕ → ℕ) (t : ℕ) :=
  ∑ j ∈ range t, if active D u i j then price D.tm (s j) else 0

theorem paid {s : ℕ → ℕ} (prof : Profile D.tm (Wall.input u u) (D.time k u) s)
    {t : ℕ} (ht : t≤D.time k u) :
    (bits D u i t).length ≤ due D u i s t := by
  let label : Fin (D.P k).states → History.Word := word D.tm (D.S (N k))
  refine (per_cut (P:=D.P k) label (history (D.P k) (D.time k) i) (wall k i)
    ((D.P k).start (Wall.input u u)) t).trans_le ?_
  unfold due
  apply sum_le_sum
  intro j hj
  have l := (mem_range.mp hj).trans_le ht
  have p := prices D u prof l
  rw [fees,orbit_add (D.P k).next j 1] at p
  unfold active
  split
  · exact p
  · exact le_rfl

theorem all_times (always : Always D u) {t : ℕ} (ht : t≤D.time k u) :
    2^target k < leftCount D u i t * 2^(bits D u i t).length := by
  have e := (faithful D u i t ht u).mpr (raw D u i t ht)
  have bound := always i _ e
  rw [same D u i t ht] at bound
  exact bound

theorem conservation (always : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s) {t : ℕ} (ht : t≤D.time k u) :
    2^target k < leftCount D u i t * 2^due D u i s t :=
  (all_times D u i always ht).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (paid D u i prof ht)))

theorem expense (always : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s) {t r : ℕ} (ht : t≤D.time k u)
    (small : leftCount D u i t ≤ 2^r) :
    target k < r+due D u i s t := by
  have e := (conservation D u i always prof ht).trans_le (Nat.mul_le_mul_right _ small)
  rw [←pow_add] at e
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp e

theorem at_layer (always : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s) {r j : ℕ}
    (h : layer D u i (2^r) j) :
    target k < r+due D u i s (j+1) :=
  expense D u i always prof h.1 h.2.2

theorem terminal (always : Always D u) :
    target k < (binary D i u).length := by
  have e := all_times D u i always (le_refl _)
  rw [(endpoints D u i).2,one_mul] at e
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp e

theorem long (big : 6≤k) (always : Always D u) : Long D u := by
  have h := loss_bound big
  exact fun i => lt_of_le_of_lt (show k^3/2≤target k by unfold target;omega)
    (terminal D u i always)

def value (s : ℕ → ℕ) := ∑ j ∈ range (D.time k u),
    if ∃ i, active D u i j then price D.tm (s j) else 0

theorem sum_charges (always : Always D u) {s : ℕ → ℕ}
    (prof : Profile D.tm (Wall.input u u) (D.time k u) s) :
    Inside.cuts k*(target k+1) ≤ value D u s := by
  have cap (i : Fin (Inside.cuts k)) : target k+1 ≤ due D u i s (D.time k u) :=
    (terminal D u i always).trans_le (paid D u i prof (le_refl _))
  have t := sum_le_sum (s:=univ) fun i _ => cap i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  apply t.trans
  unfold due value
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ i, active D u i j
  · rw [ite_eq_left h]
    exact at_most_one (D.P k) _ (Wall.once k) (history (D.P k) (D.time k))
      ((D.P k).start (Wall.input u u)) j _
  · push Not at h
    simp [h]

end
end Elevator.Volume
#print axioms Elevator.Volume.conservation
#print axioms Elevator.Volume.at_layer
#print axioms Elevator.Volume.sum_charges
