import PNP.ArithmeticTransfer

/-! Exact height-zero bills from the observed row labels or a
specified row support. Only the selected labels are enumerated. -/
namespace CoastlineQ.Own.Port
open PNP.Replay
open scoped Classical
noncomputable section

variable {E : ℕ} {Y : Type}

def labels (f : Slot E → Y) : ℕ := (Finset.univ.image f).card

def rowSelector (D : Finset Y) (f : Slot E → Y) : Matrix (Slot E) (Fin D.card) ℝ :=
  Matrix.of fun i k => if f i = (D.equivFin.symm k).val then 1 else 0

def rowValues (D : Finset Y) (g : Y → Slot E → ℝ) : Matrix (Fin D.card) (Slot E) ℝ :=
  Matrix.of fun k j => g (D.equivFin.symm k).val j

theorem row_factor (D : Finset Y) (f : Slot E → Y) (g : Y → Slot E → ℝ)
    {M : Square E} (inside : ∀ i, f i ∈ D → ∀ j, M i j = g (f i) j)
    (outside : ∀ i, f i ∉ D → ∀ j, M i j = 0) :
    rowSelector D f * rowValues D g = M := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : f i ∈ D
  · let y : D := ⟨f i,hi⟩
    rw [Finset.sum_eq_single (D.equivFin y)]
    · simp [rowSelector,rowValues,y,inside i hi j]
    · intro k _ ne
      have miss : f i ≠ (D.equivFin.symm k).val := by
        intro hit
        apply ne
        exact (D.equivFin.apply_symm_apply k).symm.trans
          (congrArg D.equivFin (show D.equivFin.symm k = y from Subtype.ext hit.symm))
      simp [rowSelector,miss]
    · simp
  have miss (k : Fin D.card) : f i ≠ (D.equivFin.symm k).val := by
    intro hit
    exact hi (hit.symm ▸ (D.equivFin.symm k).property)
  simp [rowSelector,miss,outside i hi j]

private theorem by_rows (D : Finset Y) (f : Slot E → Y) (g : Y → Slot E → ℝ)
    {M : Square E} (inside : ∀ i, f i ∈ D → ∀ j, M i j = g (f i) j)
    (outside : ∀ i, f i ∉ D → ∀ j, M i j = 0) (integer : PNP.Determinant.Dyadic 0 M) :
    ∃ b : Bill (E := E) M, b.G = 0 ∧ b.L = 0 ∧ ∀ q, b.price q = q*D.card := by
  have eq := row_factor D f g inside outside
  let part : Piece E :=
    ⟨D.card,0,rowSelector D f,rowValues D g,by rw [eq]; exact integer⟩
  have exactPart : part.matrix = M := eq
  let bill : Bill (E := E) M :=
    ⟨1,fun _ => part,0,0,by rw [Fin.sum_univ_one,exactPart,add_zero,add_zero]⟩
  refine ⟨bill,rfl,rfl,fun q => ?_⟩
  change (∑ _ : Fin 1, (q+0)*D.card) = q*D.card
  rw [Fin.sum_univ_one,Nat.add_zero]

theorem rows_bill (f : Slot E → Y) (g : Y → Slot E → ℤ) {M : Square E}
    (eq : ∀ i j, M i j = (g (f i) j : ℝ)) :
    ∃ b : Bill (E := E) M, b.G = 0 ∧ b.L = 0 ∧ ∀ q, b.price q = q*labels f := by
  unfold labels
  apply by_rows (Finset.univ.image f) f (fun y j => (g y j : ℝ)) (fun i _ => eq i)
  · intro i miss
    exact False.elim (miss (Finset.mem_image_of_mem f (Finset.mem_univ i)))
  intro i j
  exact ⟨g (f i) j,by rw [pow_zero,one_mul,eq]⟩

theorem support_bill (D : Finset (Slot E)) {M : Square E}
    (outside : ∀ i, i ∉ D → ∀ j, M i j = 0) (integer : PNP.Determinant.Dyadic 0 M) :
    ∃ b : Bill (E := E) M, b.G = 0 ∧ b.L = 0 ∧ ∀ q, b.price q = q*D.card :=
  by_rows D id (fun i j => M i j) (fun _ _ _ => rfl) outside integer

end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.row_factor
#print axioms CoastlineQ.Own.Port.rows_bill
#print axioms CoastlineQ.Own.Port.support_bill
