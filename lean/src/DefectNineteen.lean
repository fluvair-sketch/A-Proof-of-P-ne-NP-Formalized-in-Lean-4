import DefectHeight
import DefectCore

/-! Keep the original pairs (address, tag). The right side has
18 ordinary channels and (9,false). Only the last channel needs
a nonzero height. No padding to a power of two. -/
namespace DefectTensor.Nineteen
noncomputable section
open PNP PNP.Determinant
open scoped Classical

def last : Site := (9,false)
def ordinary := (Finset.univ : Finset Site).filter (fun x => x.1 ≠ 9)

theorem routes : tags False true = insert last ordinary ∧ last ∉ ordinary ∧
    ordinary.card = 18 := by
  have e : tags False true = insert last ordinary := by
    ext ⟨a,t⟩
    cases t <;> by_cases h : a = 9 <;> simp [exactly,last,tip,ordinary,h]
  have out : last ∉ ordinary := by simp [last,ordinary]
  have cnt := (counts False).2
  rw [e,Finset.card_insert_of_notMem out,ite_eq_right (by simp : ¬False)] at cnt
  exact ⟨e,out,by omega⟩

def A : Matrix Site ↥ordinary ℝ := Matrix.of fun i j => if i = j.val then 1 else 0
def B : Matrix ↥ordinary Site ℝ := Matrix.of fun i j => if i.val = j then 1 else 0

theorem standard (i j : Site) : (A * B) i j = if i ∈ ordinary ∧ i=j then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i ∈ ordinary
  · rw [Finset.sum_eq_single_of_mem (⟨i,h⟩ : ↥ordinary) (Finset.mem_univ _)]
    · simp [A,B,h]
    · intro k _ ne
      have diff : i ≠ k.val := fun eq => ne (Subtype.ext eq.symm)
      simp [A,diff]
  · have diff (k : ↥ordinary) : i ≠ k.val := fun eq => h (eq.symm ▸ k.property)
    simp [A,diff,h]

def U (q : ℕ) : Matrix Site (Fin 1) ℝ := Matrix.of fun i _ =>
  if i = last then 1 else if i = tip then 2^q else 0
def V (q : ℕ) : Matrix (Fin 1) Site ℝ := Matrix.of fun _ j =>
  if j = last then 1 else if j = tip then 1/2^q else 0
def G (q : ℕ) : Sq Site := Matrix.of fun i j =>
  if i = tip ∧ j = last then -(2:ℝ)^q else 0
def L (q : ℕ) : Sq Site := Matrix.of fun i j =>
  if i = last ∧ j = tip then -(1/(2:ℝ)^q) else 0

theorem first_height : Dyadic 0 (A * B) := by
  intro i j
  rw [standard]
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

theorem final_height (q : ℕ) : Dyadic q (U q * V q) := by
  intro i j
  have uy : ∃ z : ℤ, U q i 0 = z := by
    simp only [U,Matrix.of_apply]
    split
    · exact ⟨1,by norm_num⟩
    split
    · exact ⟨(2:ℤ)^q,by norm_cast⟩
    · exact ⟨0,by norm_num⟩
  have vy : ∃ z : ℤ, (2:ℝ)^q * V q 0 j = z := by
    simp only [V,Matrix.of_apply]
    split
    · exact ⟨(2:ℤ)^q,by simp⟩
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  obtain ⟨u,hu⟩ := uy
  obtain ⟨v,hv⟩ := vy
  exact ⟨u*v,by rw [Matrix.mul_apply,Fin.sum_univ_one,mul_left_comm,hu,hv,Int.cast_mul]⟩

theorem precise (q : ℕ) : Divisible q (G q) ∧ ∀ i j, |L q i j| ≤ 1 / (2:ℝ)^q := by
  constructor
  · intro i j
    simp only [G,Matrix.of_apply]
    split
    · exact ⟨-1,by simp⟩
    · exact ⟨0,by simp⟩
  · intro i j
    simp only [L,Matrix.of_apply]
    split
    · rw [abs_neg,abs_of_pos (by positivity)]
    · rw [abs_zero];positivity

theorem recover (q : ℕ) :
    (1 : Sq Site) = A * B + U q * V q + G q + L q := by
  ext ⟨a,t⟩ ⟨b,s⟩
  simp only [Matrix.add_apply,standard]
  rw [Matrix.mul_apply,Fin.sum_univ_one]
  by_cases ha : a = 9
  · subst a
    by_cases hb : b = 9
    · subst b
      cases t <;> cases s <;> simp [ordinary,U,V,G,L,last,tip]
    · have h := Ne.symm hb
      simp [ordinary,U,V,G,L,last,tip,hb,h]
  · simp [ordinary,U,V,G,L,last,tip,ha,Matrix.one_apply]

/-- The original endpoint at dimension 20, with independently chosen
heights and the actual sum of errors. -/
theorem required {α : Type} [Fintype α] {q : ℕ} (hq : 11 ≤ q)
    (a : α → ℕ) (C : α → Sq Site) (g l : Sq Site)
    (clears : ∀ i, Dyadic (a i) (C i)) (big : Divisible q g)
    (small : ∀ i j, |l i j| ≤ 1 / (2:ℝ)^q)
    (eq : 1 = (∑ i, C i) + g + l) :
    q * 20 ≤ ∑ i, (q + a i) * (C i).rank := by
  have sz : Fintype.card Site = 20 := by simp [Site]
  have win : (Fintype.card Site : ℝ)^2 * (1 / (2:ℝ)^q) ≤ 1/4 := by
    rw [sz,← mul_div_assoc,mul_one]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    rw [one_mul]
    exact le_trans (by norm_num : ((20:ℕ):ℝ)^2 * 4 ≤ 2^11)
      (pow_le_pow_right₀ (by norm_num) hq)
  obtain ⟨lo,hi⟩ := Analytic.det_window l small win
  rw [← sz]
  exact WeightedDet.bound q a C g l clears big eq lo hi

theorem sharp {q : ℕ} (hq : 11 ≤ q) :
    (A * B).rank = 18 ∧ (U q * V q).rank = 1 ∧
    (q+0)*(A*B).rank + (q+q)*(U q * V q).rank = q * 20 ∧
    (A*B).rank + (U q * V q).rank = (tags False true).card := by
  have r := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [Fintype.card_coe,routes.2.2] at r
  have s := (Matrix.rank_mul_le_left (U q) (V q)).trans (Matrix.rank_le_card_width (U q))
  rw [Fintype.card_fin] at s
  let c : Bool → Sq Site := fun i => if i then A*B else U q * V q
  let b : Bool → ℕ := fun i => if i then 0 else q
  have dy : ∀ i, Dyadic (b i) (c i) := by
    intro i;cases i
    · exact final_height q
    · exact first_height
  have low := required hq b c (G q) (L q) dy (precise q).1 (precise q).2
    (by rw [Fintype.sum_bool]; exact recover q)
  change q * 20 ≤ ∑ i : Bool, (q + b i) * (c i).rank at low
  rw [Fintype.sum_bool] at low
  change q*20 ≤ (q+0)*(A*B).rank + (q+q)*(U q * V q).rank at low
  rw [add_zero,add_mul,← Nat.mul_add,← Nat.mul_add] at low
  have n := Nat.le_of_mul_le_mul_left low (by omega : 0 < q)
  have b1 : (A*B).rank = 18 := by omega
  have b2 : (U q*V q).rank = 1 := by omega
  rw [b1,b2,(counts False).2,ite_eq_right (by simp : ¬False)]
  exact ⟨rfl,rfl,by omega,rfl⟩

end
end DefectTensor.Nineteen
