import VLResidueHeight

/-! Subadditivity for a mixture of different heights. Nothing is
charged at the maximum denominator across a whole bill. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open Module LinearMap
open PNP Replay
variable {I J : Type} [Fintype I] [Fintype J] {q u v h d E : ℕ}

def Budget (q : ℕ) (A : Matrix J I ℝ) (u : ℕ) :=
  (∃ h, Clear h A) ∧ Finite (image q A) ∧ Nat.card (image q A) ≤ 2^u

theorem Clear.plus {A : Matrix J I ℝ} (a : Clear h A) (d : ℕ) : Clear (d+h) A := by
  intro i j
  obtain ⟨z,hz⟩ := a i j
  refine ⟨(2:ℤ)^d*z,?_⟩
  rw [pow_add,mul_assoc,hz,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem Clear.minus {A B : Matrix J I ℝ} (a : Clear h A) (b : Clear d B) :
    Clear (d+h) (A-B) := by
  intro i j
  obtain ⟨z,hz⟩ := a.plus d i j
  obtain ⟨w,hw⟩ := b.plus h i j
  rw [Nat.add_comm h d] at hw
  exact ⟨z-w,by rw [Matrix.sub_apply,mul_sub,hz,hw,Int.cast_sub]⟩

theorem Clear.neg {A : Matrix J I ℝ} (a : Clear h A) : Clear h (-A) := by
  intro i j
  obtain ⟨z,hz⟩ := a i j
  exact ⟨-z,by rw [Matrix.neg_apply,mul_neg,hz,Int.cast_neg]⟩

theorem Budget.plus {A B : Matrix J I ℝ} (a : Budget q A u) (b : Budget q B v) :
    Budget q (A+B) (u+v) := by
  obtain ⟨⟨h,one⟩,fa,ca⟩ := a
  obtain ⟨⟨d,two⟩,fb,cb⟩ := b
  let _ := fa
  let _ := fb
  let _ := finite_sum (image q A) (image q B)
  have add : image q (A+B) ≤ image q A ⊔ image q B := by
    rw [image,add_send]
    exact LinearMap.range_add_le _ _
  refine ⟨⟨d+h,by rw [← sub_neg_eq_add];exact one.minus two.neg⟩,finite_of add,?_⟩
  rw [pow_add]
  exact (mono add).trans ((subadd _ _).trans (Nat.mul_le_mul ca cb))

theorem zero_budget (q : ℕ) : Budget q (0 : Matrix J I ℝ) 0 := by
  have k : Clear 0 (0 : Matrix J I ℝ) := fun i j => ⟨0,by simp⟩
  obtain ⟨f,a⟩ := bound k q
  rw [Matrix.rank_zero,mul_zero] at a
  exact ⟨⟨0,k⟩,f,a⟩

theorem sum_budget {α : Type} (s : Finset α) (C : α → Matrix J I ℝ) (b : α → ℕ)
    (p : ∀ i, Budget q (C i) (b i)) :
    Budget q (∑ i ∈ s, C i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero_budget (J:=J) (I:=I) q)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (p i).plus ih

def paid {A : Square E} (b : Replay.Bill (E:=E) A) := ∑ i, (b.parts i).matrix

theorem pay {A : Square E} (b : Replay.Bill (E:=E) A) (q : ℕ) :
    Budget q (paid b) (b.price q) := by
  apply sum_budget
  intro i
  let p := b.parts i
  have c : Clear p.height p.matrix := p.clears
  have a := bound c q
  exact ⟨⟨_,c⟩,a.1,a.2.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p.rank_cap))⟩

theorem relation {A : Square E} (b : Replay.Bill (E:=E) A) : A-paid b=b.G+b.L := by
  have e : A=paid b+b.G+b.L := b.identity
  exact sub_eq_iff_eq_add.mpr (e.trans (by abel))

end
end VerifierLift.Residue
