import PNP.ArithmeticTransfer

/-! Two genuinely smaller bills can attain the full diagonal price.
Both histories are fixed in advance. Each half uses one rectangular
factorization, with integer entries and zero error in every slot. -/
namespace BarrierRoundTrip.LapPrice
open PNP PNP.Replay PNP.ArithmeticTransfer
noncomputable section

variable {E q : ℕ}

/-- The coordinate projection on the selected addresses. -/
def diagonalOn (A : Finset (Slot E)) : Square E :=
  Matrix.of fun i j => if i ∈ A ∧ i = j then 1 else 0

private theorem cleared (A : Finset (Slot E)) : Determinant.Dyadic 0 (diagonalOn A) := by
  intro i j
  by_cases h : i ∈ A ∧ i = j
  · exact ⟨1, by simp only [diagonalOn, Matrix.of_apply, ite_eq_left h, pow_zero, one_mul, Int.cast_one]⟩
  · exact ⟨0, by simp only [diagonalOn, Matrix.of_apply, ite_eq_right h, mul_zero, Int.cast_zero]⟩

/-- Restrict to A, then insert the coordinates back into the full space.
This also covers the empty set with a genuine width-zero factorization. -/
theorem subset_piece (A : Finset (Slot E)) :
    ∃ p : Piece E, p.width = A.card ∧ p.height = 0 ∧ p.matrix = diagonalOn A := by
  let idx : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (by simp)
  let l : Matrix (Slot E) (Fin A.card) ℝ :=
    Matrix.of fun i k => if i = (idx.symm k).val then 1 else 0
  let r : Matrix (Fin A.card) (Slot E) ℝ :=
    Matrix.of fun k j => if (idx.symm k).val = j then 1 else 0
  have eq : l * r = diagonalOn A := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ A
    · rw [Finset.sum_eq_single_of_mem (idx ⟨i, hi⟩) (Finset.mem_univ _)]
      · simp [l, r, diagonalOn, hi]
      · intro k _ ne
        have diff : i ≠ (idx.symm k).val := by
          intro same
          have h : idx.symm k = ⟨i, hi⟩ := Subtype.ext same.symm
          exact ne (idx.symm_apply_eq.mp h)
        simp [l, diff]
    · have diff (k) : i ≠ (idx.symm k).val := fun h => hi (h.symm ▸ (idx.symm k).property)
      simp [l, diagonalOn, hi, diff]
  exact ⟨⟨A.card, 0, l, r, by rw [eq]; exact cleared A⟩, rfl, rfl, eq⟩

private theorem twice (hE : 1 ≤ E) : 2^(E-1) + 2^(E-1) = (2:ℕ)^E := by
  rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel hE]

abbrev Split (E : ℕ) := Slot E ≃ Bool × Fin (2^(E-1))

def split (hE : 1 ≤ E) : Split E :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, two_mul]
    exact (twice hE).symm)

def projection (e : Split E) (b : Bool) : Square E :=
  Matrix.of fun i j => if (e i).1 = b ∧ i = j then 1 else 0

private def left (e : Split E) (b : Bool) : Matrix (Slot E) (Fin (2^(E-1))) ℝ :=
  Matrix.of fun i k => if (e i).2 = k then (if (e i).1 = b then 1 else 0) else 0

private def right (e : Split E) (b : Bool) : Matrix (Fin (2^(E-1))) (Slot E) ℝ :=
  Matrix.of fun k j => if (b,k) = e j then 1 else 0

private theorem factor (e : Split E) (b : Bool) :
    left e b * right e b = projection e b := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e i).2 (Finset.mem_univ _)]
  · by_cases h : (e i).1 = b
    · simp [left, right, projection, ← h]
    · simp [left, projection, h]
  · intro k _ ne
    simp [left, Ne.symm ne]

theorem complement (e : Split E) :
    (1 : Square E) - projection e true = projection e false := by
  ext i j
  by_cases h : i = j
  · subst j
    cases hb : (e i).1 <;> simp [projection, hb]
  · simp [projection, h]

private def part (e : Split E) (b : Bool) : Piece E where
  width := 2^(E-1)
  height := 0
  left := left e b
  right := right e b
  clears := by
    rw [factor]
    intro i j
    by_cases h : (e i).1 = b ∧ i = j
    · exact ⟨1, by simp only [projection, Matrix.of_apply, ite_eq_left h, pow_zero, one_mul, Int.cast_one]⟩
    · exact ⟨0, by simp only [projection, Matrix.of_apply, ite_eq_right h, mul_zero, Int.cast_zero]⟩

private def bill (e : Split E) (b : Bool) (A : Square E)
    (h : A = projection e b) : Bill (E:=E) A where
  count := 1
  parts := fun _ => part e b
  G := 0
  L := 0
  identity := by
    rw [Fin.sum_univ_one, add_zero, add_zero]
    exact h.trans (factor e b).symm

def history (e : Split E) : Run E :=
  ⟨⟨1, fun _ => 0⟩, ⟨1, fun _ => projection e true⟩⟩

theorem original (e : Split E) : (history e).F = 0 := by
  simp [history, Run.F, History.value]

theorem replacement (e : Split E) : (history e).Zhat = projection e true := by
  change (∑ _i : Fin 1, projection e true) = _
  rw [Fin.sum_univ_one]

def book (e : Split E) : Book E where
  run := history e
  first := bill e false _ (by
    change 1 + (history e).F - (history e).Zhat = _
    rw [original, add_zero, replacement, complement])
  second := bill e true _ (by rw [original, replacement, sub_zero])

theorem exact_book (hE : 1 ≤ E) (hq : 4*E ≤ q) :
    ∃ u : Book E, Accurate u q ∧
      u.first.price q < q * 2^E ∧ u.second.price q < q * 2^E ∧
      u.first.price q = u.second.price q ∧ u.total q = q * 2^E ∧
      u.run.F = 0 ∧ u.run.Zhat = projection (split hE) true ∧
      u.first.G = 0 ∧ u.second.G = 0 ∧ u.first.L = 0 ∧ u.second.L = 0 := by
  let e := split hE
  have accurate : Accurate (book e) q := by
    constructor
    · intro i j
      exact ⟨0, by simp [book, bill]⟩
    · intro i j
      change |((0 : Square E) + 0) i j| ≤ _
      rw [add_zero, Matrix.zero_apply, abs_zero]
      positivity
  have price : (book e).first.price q = q * 2^(E-1) := by
    change (∑ _i : Fin 1, (q+0) * 2^(E-1)) = _
    simp
  have sum : q * 2^(E-1) + q * 2^(E-1) = q * 2^E := by
    rw [← Nat.mul_add, twice hE]
  have low : (book e).first.price q < q * 2^E := by
    have pos : 0 < q := by omega
    have : 0 < q * 2^(E-1) := by positivity
    omega
  refine ⟨book e, accurate, low, low, rfl, ?_, original e, replacement e, rfl, rfl, rfl, rfl⟩
  exact (congrArg₂ Nat.add price price).trans sum

/-- Only the first identity needs transport. All factors, error slots,
histories and charges are preserved definitionally. -/
def joint (s : Weaving.Supply) {n : ℕ} (u : Book (3*n)) : Joint s n where
  run := u.run
  first := {
    count := u.first.count
    parts := u.first.parts
    G := u.first.G
    L := u.first.L
    identity := (congrArg (fun M : Square (3*n) => M + u.run.F - u.run.Zhat)
      (KernelTensor.matrix_eq s.legal n)).trans u.first.identity
  }
  second := u.second

theorem exact_joint (s : Weaving.Supply) {n q : ℕ} (hn : 0 < n) (hq : 4*(3*n) ≤ q) :
    ∃ u : Joint s n, u.precise q ∧
      u.first.price q < q * 2^(3*n) ∧ u.second.price q < q * 2^(3*n) ∧
      u.first.price q = u.second.price q ∧ u.charge q = q * 2^(3*n) ∧
      u.run.F = 0 ∧ u.run.Zhat = projection (split (E:=3*n) (by omega)) true ∧
      u.first.G = 0 ∧ u.second.G = 0 ∧ u.first.L = 0 ∧ u.second.L = 0 := by
  obtain ⟨u, ok⟩ := exact_book (E:=3*n) (by omega) hq
  exact ⟨joint s u, ok⟩

end
end BarrierRoundTrip.LapPrice
#print axioms BarrierRoundTrip.LapPrice.subset_piece
#print axioms BarrierRoundTrip.LapPrice.exact_book
#print axioms BarrierRoundTrip.LapPrice.exact_joint
