import MSharp
import MMachine

/-! Exact finite time-space tradeoff on the library's actual TM model.
Only the simulation is indexed by the input length. The decider, the
language, the number of tapes, and its transition function stay fixed. -/
namespace KnotRoundTrip.Next.Multiple
open Complexity Complexity.SAT
open PNP.ClockBridge PNP.TriangleSimulation
open Inside Inside.Direct Finset
open scoped Classical
noncomputable section
variable {n k : ℕ} {M : TM n} {T S : ℕ → ℕ}

theorem at_size (h : M.DecidesInTimeSpace ThreeSAT.language T S) (k : ℕ) :
    ∃ (P : OneHead) (t : Data k → ℕ), runs P t ∧
      (∀ u, t u ≤ T (N k)) ∧
      populationSize k*(32*k^7) ≤ exponent M (S (N k))*(∑ u,t u) := by
  obtain ⟨P,a,f⟩ := fixed_length h (N k)
  have r (u : Data k) : ∃ j, j≤T (N k) ∧ Tape.accepts P (P.start (word u u)) j := by
    obtain ⟨j,c,e⟩ := f (word u u) (Direct.length _ _)
    rw [decide_eq_true (mt (ordinary u u).mp (fun ne => ne rfl))] at e
    exact ⟨j,c,e⟩
  choose t bound acc using r
  have ok : soundAt P k := by
    intro u v j e
    obtain ⟨_,_,g⟩ := f (word u v) (Direct.length _ _)
    exact not_not.mp (mt (ordinary u v).mpr (of_decide_eq_true (Tape.consistent g e)))
  exact ⟨P,t,acc,bound,strict ok acc ((Nat.le_succ _).trans a)⟩

theorem product (h : M.DecidesInTimeSpace ThreeSAT.language T S) (k : ℕ) :
    32*k^7 ≤ exponent M (S (N k))*T (N k) := by
  obtain ⟨_,t,_,p,q⟩ := at_size h k
  have lim : (∑ u,t u) ≤ populationSize k*T (N k) := by
    have e := sum_le_sum (s:=univ) fun u _ => p u
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,population,populationSize] using e
  have e := q.trans (Nat.mul_le_mul_left _ lim)
  rw [mul_left_comm (exponent _ _)] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.two_pow_pos _)

def constant (M : TM n) := Fintype.card M.Q + 6*(n+1)

theorem linear (M : TM n) (s : ℕ) : exponent M s ≤ constant M*(s+1) := by
  unfold exponent constant
  have a := Nat.zero_le (Fintype.card M.Q*s)
  have b := Nat.zero_le (3*s*(n+1))
  nlinarith

theorem main (h : M.DecidesInTimeSpace ThreeSAT.language T S) (k : ℕ) :
    32*k^7 ≤ constant M*((S (N k)+1)*T (N k)) := by
  rw [← mul_assoc]
  exact (product h k).trans (Nat.mul_le_mul_right _ (linear M _))

/-- Integral fourth-power form of the infinitely-often omega estimate.
The witness length r is a real input length, arbitrarily large. -/
theorem unbounded (h : M.DecidesInTimeSpace ThreeSAT.language T S) (m : ℕ) :
    ∃ r>m, (32:ℕ)^4*r^7 ≤ 1714^7*(constant M*((S r+1)*T r))^4 := by
  let k := m+1
  have p : 0<k := Nat.succ_pos _
  obtain ⟨lo,hi,_⟩ := Direct.bounds k p
  have small : k ≤ k^4 := Nat.le_self_pow (by decide) _
  have gap : m < N k := by unfold B at lo;unfold k at *;omega
  refine ⟨_,gap,?_⟩
  calc
    _ ≤ 32^4*(1714*k^4)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = 1714^7*(32*k^7)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (main h k) _)

end
end KnotRoundTrip.Next.Multiple
