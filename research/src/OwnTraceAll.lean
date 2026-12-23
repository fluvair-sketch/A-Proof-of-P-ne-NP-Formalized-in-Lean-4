import OwnTraceTime
import OwnTraceEval

/-! A fixed language of actual two-cell snapshots. The packet,
the time and the query are public. The program, its exponent and
its clock rate do not occur in the definition of the language. -/
namespace CoastlineQ.Own.TracePrice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (query Bits)
open Quant Contest
open scoped Classical
noncomputable section

def singleExp (L : Language) := ∃ K : ℕ, 0<K ∧ L∈DTIME (fun n => 2^(K*n))

theorem trace_time : singleExp TraceEval.R := by
  rw [singleExp,←TraceEval.padded]
  exact exponential TraceEval.mem_P

theorem trace : Sliced TraceEval.R := by
  intro j A x t m a v fit
  change Coast.Native.NativeFits (2*(Shore.page A x.val).length+3) t m a at fit
  change pair (Shore.page A x.val)
    (query (machine A) (2*(Shore.page A x.val).length+3) t m a v)∈TraceEval.R ↔ _
  rw [←Shore.time_level] at fit ⊢
  exact TraceEval.query_iff A x.val (v:=v) fit

theorem cofinal (collapse : Complexity.P=Complexity.NP) :
    ∃ c N, 0<c ∧ ∀ n≥N, ∃ z : Bits, z.length=n ∧ ∀ G : RawCircuit,
      G.WellFormed (14*n+27) →
      (∀ q : Bits, q.length=14*n+27 → (Binary.observe G q=true ↔ pair z q∈TraceEval.R)) →
      tiny c (count n)+4<G.length := by
  obtain ⟨_,_,_,c,h⟩ := Contest.exponential collapse
  obtain ⟨N,g⟩ := hard trace h
  exact ⟨c,N,h.positive,g⟩

/-- A constant prefix of length 4+r expands the length
progression 16n+29 to all residues mod 16. -/
theorem residue (H : ℕ) (m : ℕ) (big : 16*H+33≤m) :
    ∃ n≥H, ∃ r<16, 4+r+count n=m ∧ m≤2*count n := by
  refine ⟨(m-33)/16,by omega,(m-33)%16,by omega,?_⟩
  unfold count;omega

theorem move {c m n : ℕ} (p : 0<c) (l : m≤2*count n) :
    2^(m/(512*c))≤tiny c (count n) := by
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (show 0<256*c by omega)).mpr
  have z := Nat.div_mul_le_self m (512*c)
  rw [show 512*c=256*c*2 by ring,←Nat.mul_assoc] at z
  rw [show 512*c=256*c*2 by ring]
  omega

end
end CoastlineQ.Own.TracePrice
#print axioms CoastlineQ.Own.TracePrice.trace_time
#print axioms CoastlineQ.Own.TracePrice.trace
#print axioms CoastlineQ.Own.TracePrice.cofinal
