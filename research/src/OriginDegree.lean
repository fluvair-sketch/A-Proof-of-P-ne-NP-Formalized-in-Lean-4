import OriginCubic

/-! The polynomial clocks are included separately. Their source problems and machines depend on the requested polynomial degree. For cubic, use the original packet theorem above. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {n a : ℕ}
def cutoff := 128*513^2
theorem poly_bill (h : cutoff≤n) (a : ℕ) :
    128*(n^a+256*n*(n^a+1))^2≤n^(2*a+3) := by
  have p : 1≤n := (show 1≤cutoff by decide).trans h
  have v : 1≤n^a := Nat.one_le_pow _ _ p
  have m : n^a≤n^(a+1) := Nat.pow_le_pow_right p (by omega)
  have f : n^a+256*n*(n^a+1) ≤ 513*n^(a+1) := by
    have z := Nat.mul_le_mul_left (256*n) (by omega : n^a+1≤2*n^a)
    rw [pow_succ] at m ⊢
    nlinarith
  apply (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left f 2)).trans
  rw [mul_pow,←Nat.mul_assoc,←pow_mul,show 2*a+3=(a+1)*2+1 by omega,pow_succ]
  exact (Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_comm ..)

/-- This theorem costs n^(2a+3) on the same unpadded input length. -/
theorem polynomial_clocks (collapse : Complexity.P=Complexity.NP) (a : ℕ) :
    ∃ (j : ℕ) (M : TM j) (T : ℕ → ℕ) (e K N : ℕ), BigO T (·^e) ∧
      Pace.Exact (power (2*a+3)) M T ∧
      ∀ n≥N, n^(2*a+3)<K*(T n)^2 ∧ n/2≤spare M T n ∧
        ∀ y : Bits, y.length=spare M T n →
          ∃ x : Qualified M, (family M).packet x=inputAt M T n y ∧ length M x=n ∧
            Lock M x (elapsed M T n-5) (n^(2*a+3)) ∧
            dispersed (packet M x) (n^a) := by
  obtain ⟨j,M,T,e,t,r,h,N,d⟩ := Contest.polynomial collapse (2*a+3) (by omega)
  have honest : Pace.Exact (question (·^(2*a+3))) M T := h
  obtain ⟨K,U,_,b⟩ := Contest.pays r.1 honest (Growth.poly t)
    ⟨1,fun n p => Nat.pow_le_pow_right p (by omega)⟩ r
  refine ⟨j,M,T,e,K,N+U+cutoff+1,t,h,fun n l => ?_⟩
  obtain ⟨m,f⟩ := d n (by omega)
  refine ⟨b n (by omega),m,fun y q => ?_⟩
  obtain ⟨x,k,u,z⟩ := f y q
  exact ⟨x,k,u,z,budget z (by omega) (by rw [u];exact poly_bill (by omega) a)⟩

end
end CoastlineQ.Own.Origin
