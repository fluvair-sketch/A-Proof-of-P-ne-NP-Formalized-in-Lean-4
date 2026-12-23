import ResidueScale

/-! Check that even the entire adaptive truncated computation
fits the joint degree bound. N = 2^(4n) certificate coordinates
per row, R = 2^n rows; a single slice varies all R·N bits. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

variable {n : ℕ}

theorem degree_estimate (h : ripe n) :
    degree n≤2^(exponent n+3*exponent n*levels n) := by
  have e := h.2
  have r := (size_info h).2.2.1
  have s : rate (budget n) (trialsAt n)≤2^(3*exponent n) := by
    calc
      _ ≤ 2*(2*budget n)*budget n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r)
      _ = 2^(exponent n+exponent n+2) := by rw [budget,pow_add,pow_add];ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [degree,pow_add 2 (exponent n),pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s _)

theorem sufficient (h : ripe n) : 100*(R n*degree n+1)^2≤S n+1 := by
  let q := exponent n+3*exponent n*levels n
  have b := Nat.div_mul_le_self n (4*(levels n+1))
  change exponent n*(4*(levels n+1))≤n at b
  have j : 4*q ≤ 3*n := by unfold q;nlinarith
  have l : R n*degree n ≤ 2^(n+q) := by
    rw [pow_add];exact Nat.mul_le_mul_left _ (degree_estimate h)
  have m : R n*degree n+1 ≤ 2^(n+q+1) := by
    have p : 0<2^(n+q) := by positivity
    rw [pow_succ];omega
  have f := h.1
  calc
    _ ≤ 2^7 * (2^(n+q+1))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left m 2)
    _ = 2^(7+(n+q+1)*2) := by rw [←pow_mul,pow_add 2 7]
    _ ≤ S n := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_succ _

theorem precision (U B : BooleanOracle) (h : ripe n) :
    ∃ E : Samples (R n*S n),
      2^(n+4)*E.card≤2^(R n*S n) ∧
      window (family U (vary B n)) E (rate (budget n) (trialsAt n)^levels n) (budget n) := by
  have t := size_info h
  obtain ⟨E,p,k⟩ := iterate (basic B n) (fixed B n) U
    (show 1≤budget n by have := t.2.1;omega)
    (show 1≤trialsAt n by unfold trialsAt;omega) (levels n)
  rw [min_eq_right t.2.2.2.2.2.2] at k
  refine ⟨E,?_,k⟩
  let a := 2^(budget n+1)*2^levels n
  apply Nat.le_of_mul_le_mul_right _ (show 0<a from by unfold a;positivity)
  calc
    _ = E.card*2^trialsAt n := by rw [trialsAt,pow_add 2 (budget n+1),pow_add 2 (levels n)];unfold a;ring
    _ ≤ levels n*fee (budget n) (R n*S n) := p
    _ ≤ 2^levels n*fee (budget n) (R n*S n) :=
      Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = _ := by unfold a fee;ring

end
end KnotRoundTrip.Next.Residue
