import TallyFinish
import OracleWindow

/-! Two fixed machines give one OracleTM, uniform in A. First
compute f(x). The second machine receives its alternating merge
with the first |f(x)| answers on unary strings. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
open BarrierRoundTrip.Relative (fast)

def output (A : BooleanOracle) (f : W → W) (V : Language) : Language :=
  {x | alternate A 0 (f x)∈V}

theorem combined {f : W → W} {V : Language} (h : f∈FP) (p : V∈P) :
    ∃ r d, ∃ M : OracleTM r, ∃ T : ℕ → ℕ, BigO T (· ^ (d:ℕ)) ∧
      ∀ A : BooleanOracle, M.DecidesInTime A (output A f V) T := by
  obtain ⟨a,r,P1,t,k,g⟩ := h
  obtain ⟨b,s,P2,u,l,q⟩ := Set.mem_iUnion.mp p
  obtain ⟨d,_,bound⟩ := PNP.ClockBridge.shifted_clock q
  obtain ⟨c,_,pre⟩ := PNP.ClockBridge.shifted_clock g
  have cost : PolyBound t := ((PolyBound.id.add (PolyBound.const 2)).pow c).mono pre
  have time := ((((PolyBound.const 2).mul cost).add (PolyBound.const 2)).pow d).add
    ((PolyBound.const 7).mul cost)
  obtain ⟨e,y⟩ := (time.add (PolyBound.const 4)).bigO
  refine ⟨count r s,e,machine P1 P2,_,y,fun A x => ?_⟩
  obtain ⟨a,n,h1,run1,o1,w1⟩ := k x
  obtain ⟨b,m,h2,run2,o2,yes,no⟩ := l (alternate A 0 (f x))
  obtain ⟨i,budget,z,H,r1,fst⟩ := total P1 P2 A run1 o1 w1 run2 o2
  have size := k.output_length_le x
  have h3 : m≤(2*t x.length+2)^d := h2.trans ((bound _).trans
    (Nat.pow_le_pow_left (by rw [length_alt];omega) d))
  exact ⟨z,i,budget.trans (Nat.add_le_add_right
    (Nat.add_le_add h3 (Nat.mul_le_mul_left 7 h1)) 4),H,r1,
    fun v => fst.trans (yes v),fun v => fst.trans (no v)⟩

theorem easy {f : W → W} {V : Language} (h : f∈FP) (p : V∈P) (A : BooleanOracle) :
    fast A (output A f V) := by
  obtain ⟨r,d,M,T,b,l⟩ := combined h p
  exact ⟨r,d,M,T,b,l _⟩

end
end KnotRoundTrip.Next.Tally
