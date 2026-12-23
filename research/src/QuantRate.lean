import CoastBudget

/-! Splitting the formula budget among K local predicates and one flag.
The native encoder is charged once, after all conjunctions and protection. -/
namespace CoastlineQ.Quant.Rate
open KnotRoundTrip.Next.Coast

def share (N K : ℕ) := (N * Nat.sqrt N) / (64 * (K + 1))

theorem bound {N K z : ℕ} (n : 1024 ≤ N) (k : 0 < K)
    (room : 64 * (K + 1) ≤ N * Nat.sqrt N) (flag : z ≤ share N K) :
    Table.price (14*N+27) (K * (share N K + 1) + z + 18) ≤ N^3 := by
  have paid : 64 * (K + 1) * share N K ≤ N * Nat.sqrt N := Nat.mul_div_le _ _
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul] at paid
  have floor : 128 ≤ N * Nat.sqrt N := le_trans (by omega) room
  refine le_trans (Table.mono ?_) (Native.fee n).2
  rw [Nat.mul_add, Nat.mul_one]
  unfold Native.limit
  omega

theorem eventually (K a : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, 1024 ≤ N ∧ 64 * (K + 1) ≤ N * Nat.sqrt N ∧ a*N ≤ share N K := by
  let m := 64 * (K + 1) * (a + 1)
  refine ⟨max 1024 (m*m), ?_⟩
  intro N large
  obtain ⟨n, sq⟩ := max_le_iff.mp large
  have root : m ≤ Nat.sqrt N := Nat.le_sqrt.mpr sq
  unfold m at root
  rw [Nat.mul_add, Nat.mul_one] at root
  refine ⟨n, ?_, ?_⟩
  · have r : 64 * (K + 1) ≤ Nat.sqrt N := by omega
    simpa using Nat.mul_le_mul (show 1 ≤ N by omega) r
  · unfold share
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm a N, Nat.mul_assoc, Nat.mul_comm a]
    exact Nat.mul_le_mul_left N (by omega)

end CoastlineQ.Quant.Rate
#print axioms CoastlineQ.Quant.Rate.bound
#print axioms CoastlineQ.Quant.Rate.eventually
