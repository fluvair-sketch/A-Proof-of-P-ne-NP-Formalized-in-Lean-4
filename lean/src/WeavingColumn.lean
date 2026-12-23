import WeavingWidth

/-! A width-one settlement at the original precision for every prescribed
run.  The height grows linearly with the dimension.  It is paid in full. -/
namespace WeavingPaper.Column
open PNP PNP.Determinant PNP.Replay
noncomputable section
variable {E : ℕ}

def entry (q : ℕ) (i j : Slot E) : ℝ := (2:ℝ)^(q*i.val) / 2^(q*j.val)

theorem up (q : ℕ) (i j : Slot E) (h : i ≤ j) :
    entry q i j = 1 / (2:ℝ)^(q*(j.val-i.val)) := by
  have e : j.val = i.val + (j.val-i.val) := (Nat.add_sub_of_le h).symm
  unfold entry
  conv_lhs => rhs; rw [e, mul_add, pow_add]
  rw [div_mul_eq_div_div, div_self (by positivity)]

theorem down (q : ℕ) (i j : Slot E) (h : j ≤ i) :
    entry q i j = (2:ℝ)^(q*(i.val-j.val)) := by
  have e : i.val = (i.val-j.val) + j.val := (Nat.sub_add_cancel h).symm
  unfold entry
  conv_lhs => lhs; rw [e, mul_add, pow_add]
  rw [mul_div_cancel_right₀ _ (by positivity)]

def left (q E : ℕ) : Matrix (Slot E) (Fin 1) ℝ := Matrix.of fun i _ => (2:ℝ)^(q*i.val)
def right (q E : ℕ) : Matrix (Fin 1) (Slot E) ℝ := Matrix.of fun _ j => 1/(2:ℝ)^(q*j.val)

theorem factor (q : ℕ) (i j : Slot E) :
    (left q E * right q E) i j = entry q i j := by
  simp [left,right,Matrix.mul_apply,entry,div_eq_mul_inv]

def line (q E : ℕ) : Piece E where
  width := 1
  height := q * (2^E-1)
  left := left q E
  right := right q E
  clears := by
    intro i j
    rw [factor, entry, ← mul_div_assoc, ← pow_add]
    have h : q*j.val ≤ q*(2^E-1)+q*i.val :=
      (Nat.mul_le_mul_left q (show j.val ≤ 2^E-1 by omega)).trans (Nat.le_add_right _ _)
    let t := q*(2^E-1)+q*i.val-q*j.val
    refine ⟨(2:ℤ)^t, ?_⟩
    rw [div_eq_iff (by positivity),Int.cast_pow,Int.cast_ofNat,←pow_add,Nat.sub_add_cancel h]

def high (q E : ℕ) : Square E := Matrix.of fun i j => if j < i then -entry q i j else 0
def low (q E : ℕ) : Square E := Matrix.of fun i j => if i < j then -entry q i j else 0

theorem lattice (q E : ℕ) : Divisible q (high q E) := by
  intro i j
  by_cases h : j < i
  · let t := q*(i.val-j.val)-q
    have le : q ≤ q*(i.val-j.val) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt h)
    refine ⟨-((2:ℤ)^t),?_⟩
    simp only [high,Matrix.of_apply,ite_eq_left h,down q i j h.le,Int.cast_neg,Int.cast_pow,
      Int.cast_ofNat,mul_neg,←pow_add,t,Nat.add_sub_of_le le]
  exact ⟨0,by simp [high,h]⟩

theorem small (q : ℕ) (i j : Slot E) :
    |low q E i j| ≤ 1/(2:ℝ)^q := by
  by_cases h : i < j
  · have le : q ≤ q*(j.val-i.val) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt h)
    rw [low,Matrix.of_apply,ite_eq_left h,abs_neg,up q i j h.le,abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)
  rw [low,Matrix.of_apply,ite_eq_right h,abs_zero]
  positivity

theorem boundary (q : ℕ) (hE : 1 ≤ E) :
    ∃ i j, |low q E i j| = 1/(2:ℝ)^q := by
  have size : 2 ≤ 2^E := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hE
  let i : Slot E := ⟨0,by omega⟩
  let j : Slot E := ⟨1,by omega⟩
  have h : i < j := by change (0:ℕ)<1; decide
  refine ⟨i,j,?_⟩
  rw [low,Matrix.of_apply,ite_eq_left h,abs_neg,up q i j h.le,abs_of_pos (by positivity)]
  simp [i,j]

theorem identity (q E : ℕ) :
    (1 : Square E) = (line q E).matrix + high q E + low q E := by
  ext i j
  change _ = (left q E*right q E) i j + high q E i j + low q E i j
  rw [factor]
  rcases lt_trichotomy i j with h|h|h
  · simp [high, low, h, not_lt_of_ge h.le, h.ne]
  · subst j
    simp [high, low, down q i i le_rfl]
  · simp [high, low, h, not_lt_of_ge h.le, h.ne']

private def settleA (q : ℕ) (r : Run E) : Bill (E:=E) (r.Z-r.Zhat) where
  count := 1
  parts := fun _ => line q E
  G := high q E + (r.F-r.Zhat)
  L := low q E
  identity := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,one_smul,Run.Z]
    rw [identity q E, Run.F]
    abel

private def settleB (r : Run E) : Bill (E:=E) (r.Zhat-r.F) where
  count := 0
  parts := Fin.elim0
  G := r.Zhat-r.F
  L := 0
  identity := by simp

def book (q : ℕ) (r : Run E) : Book E := ⟨r,settleA q r,settleB r⟩

/-- Only aggregate errors are constrained.  No programmability or
    word-length bound follows from this real factorization. -/
theorem settlement (q : ℕ) (r : Run E) :
    (book q r).run=r ∧ Accurate (book q r) q ∧
    width (book q r).first + width (book q r).second=1 ∧
    overhead (book q r).first=q*(2^E-1) ∧
    (book q r).total q=q*2^E ∧
    (1 ≤ E → ∃ i j, |((book q r).first.L+(book q r).second.L) i j| = 1/(2:ℝ)^q) := by
  refine ⟨rfl,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · change Divisible q (high q E+(r.F-r.Zhat)+(r.Zhat-r.F))
    rw [add_assoc,sub_add_sub_cancel,sub_self,add_zero]
    exact lattice q E
  · change ∀ i j, |(low q E+0) i j| ≤ _
    rw [add_zero]
    exact small q
  · change (∑ _ : Fin 1, (1:ℕ)) + (∑ i : Fin 0, (Fin.elim0 i : Piece E).width) = 1
    simp
  · change (∑ _ : Fin 1, q*(2^E-1)*1) = _
    simp
  · change (∑ _ : Fin 1, (q + q*(2^E-1))*1) +
      (∑ i : Fin 0, (q + (Fin.elim0 i : Piece E).height) * (Fin.elim0 i : Piece E).width) = _
    simp
    have p : 0 < 2^E := by positivity
    simpa using (show q + q*(2^E-1) = q*2^E from by
      rw [Nat.mul_sub, mul_one]; have := Nat.le_mul_of_pos_right q p; omega)
  · change 1 ≤ E → ∃ i j, |(low q E+0) i j| = _
    rw [add_zero]
    exact boundary q

end
end WeavingPaper.Column
