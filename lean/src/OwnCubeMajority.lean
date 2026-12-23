import OwnCubeTwinsData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! With a fixed first vector, distinct second vectors give orthogonal
    sign functions of the third. A constant parity square is therefore small. -/
namespace CoastlineQ.Own.Cube.Majority
open scoped Classical
noncomputable section
variable {n : ℕ}

def mid (x y z : Fin n → Bool) : Fin n → Bool :=
  fun i => if x i=y i then x i else z i

private def sign (b : Bool) : ℤ := if b then -1 else 1
private def entry (a b c : Bool) := sign (if a=b then a else c)
private def row (x y z : Fin n → Bool) := ∏ i, entry (x i) (y i) (z i)

private theorem sign_mix (a b : Bool) :
    sign (Twins.mix a b) = sign a * sign b := by
  cases a <;> cases b <;> decide

private theorem sign_parity (w : Fin n → Bool) :
    sign (Twins.parity (List.ofFn w)) = ∏ i, sign (w i) := by
  induction n with
  | zero => simp [Twins.parity,sign]
  | succ n ih =>
    rw [List.ofFn_succ,Twins.parity,sign_mix,Fin.prod_univ_succ,ih]

private theorem pairing (a b d : Bool) :
    (∑ c : Bool, entry a b c * entry a d c) = if b=d then 2 else 0 := by
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> cases d <;> decide

private theorem orthogonal (x y u : Fin n → Bool) :
    (∑ z, row x y z * row x u z) = if y=u then (2:ℤ)^n else 0 := by
  simp only [row,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (κ:=fun _ : Fin n => Bool)
    (fun i c => entry (x i) (y i) c * entry (x i) (u i) c)]
  simp_rw [pairing]
  by_cases eq : y=u
  · subst u
    simp
  have diff : ∃ i, y i≠u i := by
    by_contra! same
    exact eq (funext same)
  obtain ⟨i,hi⟩ := diff
  rw [ite_eq_right eq]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem squares (S : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    (∑ z, (∑ y ∈ S, row x y z)^2) = (S.card:ℤ)*2^n := by
  calc
    _ = ∑ y ∈ S, ∑ z, ∑ u ∈ S, row x u z * row x y z := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ _y ∈ S, (2:ℤ)^n := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
      simp [orthogonal,hy]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem thin_at (S : Finset (Fin n → Bool)) (x : Fin n → Bool) (b : Bool)
    (flat : ∀ y∈S, ∀ z∈S, Twins.parity (List.ofFn (mid x y z))=b) :
    S.card^2≤2^n := by
  by_cases pos : 0<S.card
  · have uniform (z) (hz : z∈S) : (∑ y ∈ S, row x y z)^2 = (S.card:ℤ)^2 := by
      have same (y) (hy : y∈S) : row x y z = sign b :=
        (sign_parity (mid x y z)).symm.trans (congrArg sign (flat y hy z hz))
      rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul,mul_pow]
      cases b <;> simp [sign]
    have bound : (S.card:ℤ)*(S.card:ℤ)^2 ≤ (S.card:ℤ)*2^n := by
      rw [←squares S x]
      have keep : (∑ z ∈ S, (∑ y ∈ S, row x y z)^2) ≤ ∑ z, (∑ y ∈ S, row x y z)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_congr rfl uniform,Finset.sum_const,nsmul_eq_mul] at keep
      exact keep
    exact Nat.le_of_mul_le_mul_left (by exact_mod_cast bound) pos
  rw [show S.card=0 by omega]
  simp

theorem thin (S : Finset (Fin n → Bool))
    (flat : ∀ x∈S, ∀ y∈S, ∀ z∈S, Twins.parity (List.ofFn (mid x y z))=false) :
    S.card^2≤2^n := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  exact thin_at S x false (flat x hx)

end
end CoastlineQ.Own.Cube.Majority
#print axioms CoastlineQ.Own.Cube.Majority.thin_at
#print axioms CoastlineQ.Own.Cube.Majority.thin
