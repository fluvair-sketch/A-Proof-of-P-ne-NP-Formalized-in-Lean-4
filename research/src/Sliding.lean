import MovingFrame

namespace Sliding
open GateSelf WalshCube
open scoped Classical

noncomputable section

/-- Consecutive windows of length `n`; the last input coordinate is unused. -/
def block {n r : ℕ} (u : Vec n) (v : Vec (n + r)) : Vec r :=
  fun i => ∑ j : Fin n, u j * v ⟨i.val + j.val, by omega⟩

private def slot {n r : ℕ} (i : Fin r) (j : Fin n) : Fin (n + r) :=
  ⟨i.val + j.val, by omega⟩

/-- The coefficient of degree `k` in the product of the two coefficient lists. -/
private def weight {n r : ℕ} (a : Vec r) (u : Vec n) : Vec (n + r) :=
  fun k => ∑ i : Fin r, ∑ j : Fin n,
    a i * u j * (if k = slot i j then (1 : F) else 0)

private theorem block_chi {n r : ℕ} (a : Vec r) (u : Vec n) (v : Vec (n + r)) :
    chi a (block u v) = chi v (weight a u) := by
  have hd : dot v (weight a u) = dot a (block u v) := by
    simp only [dot, weight, block, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem (slot i j) (Finset.mem_univ _)]
    · simp only [ite_true,mul_one]
      rw [mul_comm (v (slot i j)), mul_assoc]
      rfl
    · intro k _ ne;rw [ite_eq_right ne,mul_zero,mul_zero]
  unfold chi
  rw [hd]

private theorem first_nonzero {m : ℕ} (u : Vec m) (hu : u ≠ 0) :
    ∃ i : Fin m, u i ≠ 0 ∧ ∀ j : Fin m, u j ≠ 0 → i.val ≤ j.val := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
  let s := Finset.univ.filter (fun i : Fin m => u i ≠ 0)
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro j hj
  exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- At the sum of the least nonzero indices, exactly one product survives. -/
private theorem weight_ne_zero {n r : ℕ} (a : Vec r) (ha : a ≠ 0) (u : Vec n) (hu : u ≠ 0) :
    weight a u ≠ 0 := by
  obtain ⟨i, hi, ai⟩ := first_nonzero a ha
  obtain ⟨j, hj, uj⟩ := first_nonzero u hu
  have off (p : Fin r) (q : Fin n) (hne : p ≠ i ∨ q ≠ j) :
      a p * u q * (if slot i j = slot p q then (1 : F) else 0) = 0 := by
    by_cases hp : a p = 0
    · rw [hp, zero_mul, zero_mul]
    by_cases hq : u q = 0
    · rw [hq, mul_zero, zero_mul]
    have lp := ai p hp
    have lq := uj q hq
    have hslot : slot i j ≠ slot p q := by
      intro h
      have e := congrArg Fin.val h
      change i.val + j.val = p.val + q.val at e
      rcases hne with hpi | hqj
      · exact hpi (Fin.ext (by omega))
      · exact hqj (Fin.ext (by omega))
    rw [ite_eq_right hslot, mul_zero]
  have coeff : weight a u (slot i j) = a i * u j := by
    unfold weight
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [ite_eq_left rfl, mul_one]
      · exact fun q _ hq => off i q (Or.inr hq)
    · exact fun p _ hp => Finset.sum_eq_zero fun q _ => off p q (Or.inl hp)
  intro hz
  have h0 : weight a u (slot i j) = 0 := congrFun hz (slot i j)
  exact mul_ne_zero hi hj (coeff.symm.trans h0)

private theorem weight_injective {n r : ℕ} (a : Vec r) (ha : a ≠ 0) :
    Function.Injective (weight (n := n) a) := by
  intro x y hxy
  by_contra hne
  apply weight_ne_zero a ha (x - y) (sub_ne_zero.mpr hne)
  have sub : weight a (x - y) = weight a x - weight a y := by
    funext k
    simp only [weight, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [sub, hxy, sub_self]

theorem orth {n r : ℕ} (a : Vec r) (ha : a ≠ 0) (x y : Vec n) :
    (∑ v : Vec (n + r), chi a (block x v) * chi a (block y v)) =
      if x = y then (Fintype.card (Vec (n + r)) : ℚ) else 0 := by
  simp only [block_chi, WalshCube.orth, (weight_injective (n := n) a ha).eq_iff]

end
end Sliding
