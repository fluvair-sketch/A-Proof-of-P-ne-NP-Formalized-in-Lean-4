import DensePanel
import Mathlib.Data.Nat.Log

/-! Infinitely often, a quadratic time-space product up to one
logarithm. These are standard deterministic machines on complete
binary inputs. No restriction on algorithms or order of queries. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {M : TM n} {T S : ℕ → ℕ} {s : Bool}

def bill (M : TM n) (T S : ℕ → ℕ) (N : ℕ) := Multiple.constant M*((S N+1)*T N)
theorem cost {N c : ℕ} (t : c≤Multiple.exponent M (S N)*T N) :
    c≤bill M T S N := by
  have a := t.trans (Nat.mul_le_mul_right (T N) (Multiple.linear M (S N)))
  rw [bill,←mul_assoc];exact a

theorem full_panel (h : M.DecidesInTimeSpace (Spot.problem s) T S) (k : ℕ) :
    bits k*(2*(10*gapCount k+192*k^3+128*k^2)) ≤
      Multiple.exponent M (S (boardSize k))*T (boardSize k) := by
  rw [←space]
  exact (panel s k).physical (many k) h

theorem raw_cnf (h : M.DecidesInTimeSpace SAT.language T S) (k : ℕ) :
    bits k*(10*gapCount k+192*k^3+128*k^2) ≤
      Multiple.exponent M (S (size k))*T (size k) := by
  rw [←space]
  exact (cnf k).physical (many k) h

theorem asymptotic {k N A B w : ℕ} (lo : 2^k≤N) (hi : N≤A*gapCount k)
    (r : bits k*(B*gapCount k)≤w) :
    B*N^2 ≤ A^2*Nat.log 2 N*w := by
  have u := Nat.le_log_of_pow_le (by decide : 1<2) lo
  calc
    B*N^2 ≤ B*(A*gapCount k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = A^2*k*(bits k*(B*gapCount k)) := by unfold bits gapCount;ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ u) r

/-- The extra factor (S+1) accounts for the physical writable storage.
The bound alone is compatible with polynomial time. -/
theorem lower (h : M.DecidesInTimeSpace (Spot.problem s) T S) (m : ℕ) :
    ∃ N>m, 20*N^2 ≤ 1146^2*Nat.log 2 N*bill M T S N := by
  let k := m+1
  obtain ⟨_,_,_,lo,hi⟩ := scale (show 0<k from Nat.succ_pos _)
  have p := cost (full_panel h k)
  refine ⟨boardSize k,(Nat.lt_two_pow_self (n:=m)).trans_le
    ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ m)).trans lo),
    asymptotic lo hi ?_⟩
  exact le_trans (Nat.mul_le_mul_left _ (by omega : 20*gapCount k≤
    2*(10*gapCount k+192*k^3+128*k^2))) p

theorem sat_lower (h : M.DecidesInTimeSpace SAT.language T S) (m : ℕ) :
    ∃ N>m, 10*N^2 ≤ 378^2*Nat.log 2 N*bill M T S N := by
  let k := m+1
  obtain ⟨a,b,hi,_,_⟩ := scale (show 0<k from Nat.succ_pos _)
  have lo := a.trans b
  have p := cost (raw_cnf h k)
  refine ⟨size k,(Nat.lt_two_pow_self (n:=m)).trans_le
    ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ m)).trans lo),
    asymptotic lo hi ?_⟩
  exact le_trans (Nat.mul_le_mul_left _ (by omega : 10*gapCount k≤
    10*gapCount k+192*k^3+128*k^2)) p

end
end KnotRoundTrip.Next.Dense
