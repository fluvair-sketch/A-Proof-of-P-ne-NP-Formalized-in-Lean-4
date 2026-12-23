import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-! Elementary counting by the total unary encoding length. -/
namespace VerifierLift.Count
noncomputable section
open Finset Real

def weight (m k : ℕ) : ℝ := Real.exp (-(k:ℝ) / m)

theorem nonneg (m k : ℕ) : 0 ≤ weight m k := (Real.exp_pos _).le

theorem weight_add (m a b : ℕ) : weight m (a+b) = weight m a * weight m b := by
  unfold weight
  rw [Nat.cast_add,neg_add,add_div,Real.exp_add]

theorem antitone {m a b : ℕ} (h : a ≤ b) : weight m b ≤ weight m a := by
  unfold weight
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (Nat.cast_le.mpr h)) (by positivity))

/-- Telescoping version of 2/(exp(2/m)-1) ≤ m. -/
theorem literal_sum {m : ℕ} (hm : 0 < m) (L : ℕ) :
    (∑ i : Fin L, 2 * weight m (2*(i.val+1))) ≤ m := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have step (n : ℕ) : 2 * weight m (2*(n+1)) ≤
      (m:ℝ) * (weight m (2*n) - weight m (2*(n+1))) := by
    have eq : weight m (2*n) = weight m (2*(n+1)) * Real.exp (2/m) := by
      unfold weight
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2/m))
      (nonneg m (2*(n+1)))
    rw [← eq,mul_add,mul_one] at h
    have aux := (le_sub_iff_add_le.mpr h)
    rw [← mul_div_assoc] at aux
    rw [mul_comm (m:ℝ)]
    exact (mul_comm _ _).le.trans ((div_le_iff₀ mp).mp aux)
  have tel (k : ℕ) : (∑ i : Fin k, 2 * weight m (2*(i.val+1))) ≤
      (m:ℝ) * (1 - weight m (2*k)) := by
    induction k with
    | zero => simp [weight]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      linarith only [ih,step k]
  exact (tel L).trans ((mul_le_of_le_one_right mp.le)
    (sub_le_self _ (nonneg m _)))

variable {C : Type}

def catalog (U : Finset C) (cost : C → ℕ) (L : ℕ) :=
  U.powerset.filter (fun S => ∑ c ∈ S, cost c ≤ L)

theorem total_bound (U : Finset C) (cost : C → ℕ) {L m : ℕ} (hm : 0 < m)
    (budget : L ≤ m^4) (mass : ∑ c ∈ U, weight m (cost c) ≤ (m:ℝ)^3) :
    (catalog U cost L).card ≤ 2^(4*m^3) := by
  classical
  let small := catalog U cost L
  let w := fun i => weight m (cost i)
  have term (S : Finset C) : ∏ i ∈ S, w i = weight m (∑ i ∈ S, cost i) := by
    induction S using Finset.induction_on with
    | empty => simp [weight]
    | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,weight_add]
  have lo : (small.card:ℝ) * weight m L ≤ Real.exp ((m:ℝ)^3) := by
    calc
      _ = ∑ _S ∈ small, weight m L := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ S ∈ small, ∏ i ∈ S, w i := by
        refine sum_le_sum fun S h => ?_
        rw [term]
        exact antitone (mem_filter.mp h).2
      _ ≤ ∑ S ∈ U.powerset, ∏ i ∈ S, w i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun S _ _ => prod_nonneg fun i _ => nonneg m (cost i))
      _ = ∏ i ∈ U, (1+w i) := (prod_one_add U).symm
      _ ≤ Real.exp (∑ i ∈ U, w i) := Real.prod_one_add_le_exp_sum U (fun i => nonneg m (cost i))
      _ ≤ _ := Real.exp_le_exp.mpr mass
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have he : weight m (m^4) = Real.exp (-((m:ℝ)^3)) := by
    unfold weight
    rw [Nat.cast_pow]
    congr 1
    rw [div_eq_iff mp.ne']
    ring
  have le : (small.card:ℝ) ≤ Real.exp ((m:ℝ)^3 + (m:ℝ)^3) := by
    have lower := (mul_le_mul_of_nonneg_left (antitone (m:=m) budget)
      (Nat.cast_nonneg (α:=ℝ) small.card)).trans lo
    rw [he,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at lower
    rw [Real.exp_add]
    exact lower
  have approx : Real.exp 1 ≤ (2:ℝ)^2 := by
    exact (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  have final : (small.card:ℝ) ≤ (2:ℝ)^(4*m^3) := by
    refine le.trans ?_
    rw [show (m:ℝ)^3+(m:ℝ)^3 = ((2*m^3 : ℕ):ℝ)*1 by push_cast;ring,Real.exp_nat_mul,
      show 4*m^3 = 2*(2*m^3) by ring,pow_mul (2:ℝ)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le approx _
  exact_mod_cast final

end
end VerifierLift.Count
