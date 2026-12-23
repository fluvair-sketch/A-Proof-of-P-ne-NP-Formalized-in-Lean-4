import VLSignalMix

/-!
An exact counting identity at constant dimension and constant
precision. The same three entries of a fixed public argument are
checked for every table and all multiplicity choices.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP
open Inventory (Row)
open Single (pass good number)
variable {m d L k : ℕ}

def volume (L k : ℕ) := (2^k)^Fintype.card (Row L)
def baseline (m d L k : ℕ) :=
  ∑ p : Single.Raw m, Nat.card (cheap (Single.flag m d L p) k)

theorem summand (p : Single.Raw m) (d L : ℕ) (h : 6≤k) :
    Nat.card (cheap (Single.flag m d L p) k)*2^k=
      volume L k*(1+(2^k-1)*(if p∈good m d L then 1 else 0)) := by
  have g := frequency (Single.flag m d L p) h
  by_cases ok : p∈good m d L
  · rw [ite_eq_right (mt (fails_iff p d L).mp (not_not.mpr ok)),mul_one] at g
    rw [ite_eq_left ok,mul_one,g,Nat.add_sub_of_le (show 1≤(2:ℕ)^k from Nat.one_le_pow _ _ (by decide))]
    rfl
  · rw [ite_eq_left ((fails_iff p d L).mpr ok)] at g
    rw [ite_eq_right ok,mul_zero,add_zero,mul_one]
    exact g

theorem counts (m d L : ℕ) (h : 6≤k) :
    baseline m d L k * 2^k = volume L k *
      (number m+(2^k-1)*pass m d L) := by
  have b : ∑ p : Single.Raw m,(if p∈good m d L then 1 else 0 : ℕ) = pass m d L := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    have e : Finset.univ.filter (fun p => p∈good m d L) = good m d L := by ext;simp
    rw [e];rfl
  rw [baseline,Finset.sum_mul]
  simp_rw [summand _ d L h]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,b,Finset.sum_const,
      Finset.card_univ,smul_eq_mul,mul_one,Single.tables,number]

theorem minimum_count (m d L : ℕ) (h : 6≤k) :
    baseline m d L k*2^k=volume L k*number m ↔ pass m d L=0 := by
  have b : 0<volume L k := by unfold volume;positivity
  have p : 0<2^k-1 := by
    have t : 1<(2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    omega
  rw [counts _ _ _ h,mul_right_inj' b.ne',add_eq_left,mul_eq_zero,
    or_iff_right p.ne']

theorem fixed_precision :
    ArithmeticTransfer.SourceTransfer ↔
    ∀ m≥2, ∃ L, baseline m m L 23 * 2^23=volume L 23 * number m := by
  rw [transfer.1]
  apply forall_congr'
  intro m
  apply forall_congr'
  intro big
  apply exists_congr
  intro L
  exact (exact_step (by omega : 0<m) _ _).trans (minimum_count m m L (by decide : 6≤23)).symm

theorem one_history_per_table (big : 2≤m) (d L : ℕ) :
    (∀ p : Single.Raw m, ∃ a : Copies (Row L) 23,
      IsLeast (costs false true 24 (history (Single.flag m d L p) a)) 1537) ↔
    jump m d L := by
  rw [exact_step (by omega : 0<m),Single.empty]
  constructor
  · intro h p
    obtain ⟨a,high⟩ := h p
    have low := point (Single.flag m d L p) a (by decide : 6≤23)
    by_contra no
    have z : live (Single.flag m d L p)=∅ := by
      ext u
      have bad : ¬Single.flag m d L p u := fun q => no ⟨u.val,u.property,q⟩
      simp [live,bad]
    have ok : a∈LinearMap.ker (sumMap (Single.flag m d L p) 23) := by
      rw [LinearMap.mem_ker];simp [sumMap,z]
    rw [ite_eq_left ok,add_zero] at low
    exact (by decide : 1537≠24*64) (IsLeast.unique high low)
  · intro all p
    obtain ⟨x,b,z⟩ := all p
    have some : ∃ u, Single.flag m d L p u := ⟨⟨x,b⟩,z⟩
    obtain ⟨a,h⟩ := onto _ some 23 1
    have n : a∉LinearMap.ker (sumMap (Single.flag m d L p) 23) := by
      rw [LinearMap.mem_ker,h]
      exact mt ZMod.one_eq_zero_iff.mp (by decide : (2:ℕ)^23 ≠ 1)
    have hit := point (Single.flag m d L p) a (by decide : 6≤23)
    rw [ite_eq_right n] at hit
    exact ⟨a,hit⟩

end
end VerifierLift.Signal
