import PNP.ArithmeticTransfer

/-! Factor a diagonal projection through precisely its selected coordinates. -/
namespace CoastlineQ.Own.Port
open PNP.Replay
noncomputable section
variable {E : ℕ}

def diag (S : Finset (Slot E)) : Square E :=
  Matrix.of fun i j => if i=j ∧ i∈S then 1 else 0

theorem diag_compl (S : Finset (Slot E)) : 1 - diag S = diag Sᶜ := by
  ext i j
  by_cases eq : i=j
  · subst j
    by_cases hi : i∈S <;> simp [diag,hi]
  · simp [diag,eq]

/-- Each column is the standard basis vector of one member of S. -/
def diagColumns (S : Finset (Slot E)) : Matrix (Slot E) (Fin S.card) ℝ :=
  Matrix.of fun i k => if i=(S.equivFin.symm k).val then 1 else 0

theorem diag_factor (S : Finset (Slot E)) :
    diagColumns S * (diagColumns S).transpose = diag S := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i∈S
  · let a : S := ⟨i,hi⟩
    rw [Finset.sum_eq_single (S.equivFin a)]
    · simp [diagColumns,diag,a,hi,eq_comm]
    · intro k _ ne
      have h : i ≠ (S.equivFin.symm k).val := by
        intro e
        apply ne
        exact (S.equivFin.apply_symm_apply k).symm.trans
          (congrArg S.equivFin (show S.equivFin.symm k = a from Subtype.ext e.symm))
      simp [diagColumns,h]
    · simp
  · have h (k : Fin S.card) : i ≠ (S.equivFin.symm k).val := by
      intro e
      exact hi (e.symm ▸ (S.equivFin.symm k).property)
    simp [diagColumns,h,diag,hi]

def diagPiece (S : Finset (Slot E)) : Piece E where
  width := S.card
  height := 0
  left := diagColumns S
  right := (diagColumns S).transpose
  clears := by
    rw [diag_factor]
    intro i j
    refine ⟨if i=j ∧ i∈S then 1 else 0,?_⟩
    by_cases h : i=j ∧ i∈S <;> simp [diag,h]

theorem diagPiece_matrix (S : Finset (Slot E)) : (diagPiece S).matrix = diag S :=
  diag_factor S

theorem diag_piece (S : Finset (Slot E)) :
    ∃ a : Piece E, a.height=0 ∧ a.width=S.card ∧ a.matrix=diag S :=
  ⟨diagPiece S,rfl,rfl,diagPiece_matrix S⟩

def diagBill (S : Finset (Slot E)) {M : Square E} (eq : M=diag S) : Bill (E:=E) M where
  count := 1
  parts := fun _ => diagPiece S
  G := 0
  L := 0
  identity := by simpa [diagPiece_matrix] using eq

theorem diagBill_price (S : Finset (Slot E)) {M : Square E} (eq : M=diag S) (q : ℕ) :
    (diagBill S eq).price q = q*S.card := by
  change (∑ _ : Fin 1, (q+0)*S.card) = q*S.card
  rw [Fin.sum_univ_one,Nat.add_zero]

theorem diag_bill (S : Finset (Slot E)) {M : Square E} (eq : M=diag S) :
    ∃ b : Bill (E:=E) M, b.G=0 ∧ b.L=0 ∧ ∀ q, b.price q=q*S.card :=
  ⟨diagBill S eq,rfl,rfl,diagBill_price S eq⟩

end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.diag_compl
#print axioms CoastlineQ.Own.Port.diag_piece
#print axioms CoastlineQ.Own.Port.diag_bill
