import ResidueRows
import TicketMinimum

/-! Explicit subexponential oracle budget, and enough room for
exponentially many advice bits. All ordinary polynomials are beaten.
The choice of the free column will work for all sufficiently
large input lengths, without a different condition per machine. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open Polynomial (X)
def levels (n : ℕ) := Nat.log 2 n+1
def exponent (n : ℕ) := n/(4*(levels n+1))
def budget (n : ℕ) := 2^exponent n
def trialsAt (n : ℕ) := budget n+1+(levels n+(n+4))
def quota (n : ℕ) := 2^(n-4)
def degree (n : ℕ) := budget n*rate (budget n) (trialsAt n)^levels n
def ripe (n : ℕ) := 20≤n ∧ levels n+2≤exponent n

theorem height (n : ℕ) : n<2^levels n := Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem dominates (c : ℕ) : ∃ K, ∀ n≥K, c*levels n+2≤exponent n := by
  let p : Polynomial ℕ := (Polynomial.C c*(X+1)+2)*(4*(X+2))
  obtain ⟨k,t⟩ := Turns.poly p
  refine ⟨2^k,fun n h => ?_⟩
  have a : n≠0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) h)
  have f := (t (Nat.log 2 n) ((Nat.le_log_iff_pow_le (by decide) a).mpr h)).le.trans
      (Nat.pow_log_le_self 2 a)
  rw [exponent,Nat.le_div_iff_mul_le (by positivity)]
  simpa [p,levels,add_assoc] using f

theorem later : ∃ K, ∀ n≥K, ripe n := by
  obtain ⟨k,t⟩ := dominates 1
  exact ⟨max k 20,fun n l => ⟨by omega,by simpa using t n (by omega)⟩⟩

theorem roomy (p : Polynomial ℕ) : ∃ K, ∀ n≥K, p.eval n ≤ budget n := by
  obtain ⟨c,t,h⟩ := (BigO.of_polynomial_bound p (f:=fun i => p.eval i) (fun _ => le_rfl)).exists_nat_bound
  obtain ⟨k,v⟩ := dominates (c+p.natDegree)
  refine ⟨max k t,fun n a => ?_⟩
  have g := v n (by omega)
  rw [add_mul] at g
  have l : c≤c*levels n := Nat.le_mul_of_pos_right c (Nat.succ_pos _)
  calc
    _ ≤ c*n^p.natDegree := h n (by omega)
    _ ≤ 2^c*(2^levels n)^p.natDegree :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (height n).le _)
    _ = 2^(c+p.natDegree*levels n) := by rw [←pow_mul,mul_comm (levels n),pow_add]
    _ ≤ budget n := Nat.pow_le_pow_right (by decide) (by omega)

variable {n : ℕ}
theorem size_info (h : ripe n) :
    levels n≤n ∧ 2*n+6≤budget n ∧ trialsAt n≤2*budget n ∧
    budget n+1≤quota n ∧ n+4≤quota n ∧ R n=16*quota n ∧
    budget n≤n^(2^levels n) := by
  have s : 20≤n := h.1
  have e := h.2
  have b := Nat.div_mul_le_self n (4*(levels n+1))
  change exponent n*(4*(levels n+1))≤n at b
  have f : 4*exponent n≤n := by
    rw [←Nat.mul_assoc,mul_comm (exponent n) 4] at b
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans b
  have r : 2*n+6≤budget n := by
    have v := Nat.pow_le_pow_right Nat.zero_lt_two e
    rw [pow_add] at v
    have := height n
    unfold budget
    omega
  have j : budget n+1≤quota n := by
    have p : 0<budget n := by unfold budget;positivity
    have u : 2^(exponent n+1)≤quota n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at u
    unfold budget at *
    omega
  refine ⟨by omega,r,by unfold trialsAt;omega,j,by omega,?_,?_⟩
  · rw [R,quota,show 16=2^4 from rfl,←pow_add,Nat.add_sub_of_le (by omega : 4≤n)]
  exact (Nat.pow_le_pow_left (by omega : 2≤n) _).trans
    (Nat.pow_le_pow_right (by omega) ((show exponent n≤n by omega).trans (height n).le))

end
end KnotRoundTrip.Next.Residue
