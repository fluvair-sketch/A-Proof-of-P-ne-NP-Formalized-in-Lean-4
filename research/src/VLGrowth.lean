import VLGenerator
import Mathlib.Algebra.BigOperators.Intervals

/-!
Elementary two-sided estimates for the exact batch width. It grows
as 2^Theta(sqrt L) along even lengths; odd lengths have no legal input.
-/
namespace VerifierLift.Zeta
noncomputable section
open Finset VerifierLift.Count
open scoped Classical
variable {C : Type}

theorem catalog_1d (U : Finset C) (cost : C → ℕ) {L m : ℕ} (hm : 0 < m)
    (budget : L ≤ m^2) (mass : ∑ c ∈ U, weight m (cost c) ≤ (m:ℝ)) :
    (catalog U cost L).card ≤ 2^(4*m) := by
  classical
  let small := catalog U cost L
  let w := fun i => weight m (cost i)
  have term (S : Finset C) : ∏ i ∈ S, w i = weight m (∑ i ∈ S, cost i) := by
    induction S using Finset.induction_on with
    | empty => simp [weight]
    | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,weight_add]
  have lo : (small.card:ℝ) * weight m L ≤ Real.exp ((m:ℝ)) := by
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
  have he : weight m (m^2) = Real.exp (-((m:ℝ))) := by
    unfold weight
    rw [Nat.cast_pow]
    congr 1
    rw [div_eq_iff mp.ne']
    ring
  have le : (small.card:ℝ) ≤ Real.exp ((m:ℝ) + (m:ℝ)) := by
    have lower := (mul_le_mul_of_nonneg_left (antitone (m:=m) budget)
      (Nat.cast_nonneg (α:=ℝ) small.card)).trans lo
    rw [he,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at lower
    rw [Real.exp_add]
    exact lower
  have approx : Real.exp 1 ≤ (2:ℝ)^2 := by
    exact (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  have final : (small.card:ℝ) ≤ (2:ℝ)^(4*m) := by
    refine le.trans ?_
    rw [show (m:ℝ)+(m:ℝ) = ((2*m : ℕ):ℝ)*1 by push_cast;ring,Real.exp_nat_mul,
      show 4*m = 2*(2*m) by ring,pow_mul (2:ℝ)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le approx _
  exact_mod_cast final

variable {L s k : ℕ}
theorem odd (h : L%2=1) : dimension L = 19 := by
  have z : faces L = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a mem
    obtain ⟨c,t,eq,_⟩ := (criterion _).mp mem
    omega
  simp [dimension,z]

theorem upper_count (hs : 0 < s) (budget : L ≤ s^2) :
    dimension L ≤ 19+2^(4*s) := by
  let cost := fun i : ℕ => 2*(i+1)
  have mass : ∑ i ∈ range (L+1), weight s (cost i) ≤ (s:ℝ) := by
    have step := literal_sum hs (L+1)
    have halve : ∑ i : Fin (L+1), weight s (cost i.val) ≤ (s:ℝ) := by
      refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) step
      have h := nonneg s (cost i.val)
      change weight s (cost i.val) ≤ 2*weight s (cost i.val)
      linarith
    rw [← Fin.sum_univ_eq_sum_range (fun i => weight s (cost i))]
    exact halve
  have sub : faces L ⊆ catalog (range (L+1)) cost L := by
    intro a ha
    obtain ⟨c,t,eq,le,sm,_⟩ := (criterion _).mp ha
    refine mem_filter.mpr ⟨(mem_filter.mp ha).1,?_⟩
    unfold cost
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
    omega
  exact Nat.add_le_add_left ((Finset.card_le_card sub).trans (catalog_1d _ _ hs budget mass)) _

theorem lower_count (parity : L%2=0) (budget : k*k + 13*k + 14 ≤ L) :
    19 + 2^k ≤ dimension L := by
  have fit : range k ∈ faces L := by
    have nonneg : k ≤ k*k := by
      cases k with
      | zero => rfl
      | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
    rw [criterion]
    refine ⟨k+1,L/2-7*(k+1),by omega,by rw [card_range];omega,?_,?_⟩
    · have h := sum_range_id_mul_two k
      have eq : k*(k-1)+k = k*k := by
        cases k with
        | zero => rfl
        | succ k =>
          rw [Nat.add_sub_cancel]
          ring
      omega
    · rw [card_range]
      omega
  have sub : (range k).powerset ⊆ faces L := fun _ h => down (mem_powerset.mp h) fit
  have le := card_le_card sub
  rw [card_powerset,card_range] at le
  exact Nat.add_le_add_left le _

end
end VerifierLift.Zeta
