import LapPrice

/-! The original Replay charges for an arbitrary diagonal partition.
A lower bound on an isolated bill requires its own error bound. The
two-bill lower bound uses only the original joint error bound. -/
namespace BarrierRoundTrip.LapPrice
open PNP PNP.Replay PNP.ArithmeticTransfer
open scoped Classical
noncomputable section
variable {E q : ℕ}

theorem left_over (A : Finset (Slot E)) :
    (1 : Square E) - diagonalOn A = diagonalOn Aᶜ := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hit : i ∈ A <;> simp [diagonalOn,hit]
  · simp [diagonalOn,h]

def exactBill (A : Finset (Slot E)) : Bill (E:=E) (diagonalOn A) where
  count := 1
  parts := fun _ => (subset_piece A).choose
  G := 0
  L := 0
  identity := by
    rw [Fin.sum_univ_one,add_zero,add_zero]
    exact (subset_piece A).choose_spec.2.2.symm

theorem charge_exact (A : Finset (Slot E)) (q : ℕ) :
    (exactBill A).price q = q*A.card := by
  let p := (subset_piece A).choose
  change (∑ _i : Fin 1, (q+p.height) * p.width) = _
  rw [Fin.sum_univ_one,(subset_piece A).choose_spec.1,(subset_piece A).choose_spec.2.1,add_zero]

def costed (A : Finset (Slot E)) : Run E :=
  ⟨⟨0,fun _ => 0⟩,⟨1,fun _ => diagonalOn A⟩⟩

theorem entries (A : Finset (Slot E)) :
    (costed A).F = 0 ∧ (costed A).Zhat = diagonalOn A := by
  constructor
  · simp [Run.F,costed,History.value]
  · change (∑ _i : Fin 1, diagonalOn A) = _
    rw [Fin.sum_univ_one]

/-- Transport only the matrix equation. Prices and errors are unchanged. -/
def move {M N : Square E} (h : M = N) (b : Bill (E:=E) N) : Bill (E:=E) M :=
  ⟨b.count,b.parts,b.G,b.L,h.trans b.identity⟩

def assemble (A : Finset (Slot E)) (l : Bill (E:=E) (diagonalOn Aᶜ))
    (r : Bill (E:=E) (diagonalOn A)) : Book E where
  run := costed A
  first := move (by
    change 1 + (costed A).F - (costed A).Zhat = _
    rw [(entries A).1,add_zero,(entries A).2,left_over]) l
  second := move (by rw [(entries A).1,(entries A).2,sub_zero]) r

def partitionBook (A : Finset (Slot E)) : Book E := assemble A (exactBill Aᶜ) (exactBill A)

theorem partition_ok (A : Finset (Slot E)) (q : ℕ) : Accurate (partitionBook A) q := by
  constructor
  · intro i j
    exact ⟨0,by simp [partitionBook,assemble,move,exactBill]⟩
  · intro i j
    change |((0 : Square E) + 0) i j| ≤ _
    rw [add_zero,Matrix.zero_apply,abs_zero]
    positivity

theorem bills (A : Finset (Slot E)) (q : ℕ) :
    (partitionBook A).first.price q = q*(2^E-A.card) ∧
    (partitionBook A).second.price q = q*A.card ∧
    (partitionBook A).total q = q*2^E := by
  have l : (partitionBook A).first.price q = q*Aᶜ.card := charge_exact Aᶜ q
  have r : (partitionBook A).second.price q = q*A.card := charge_exact A q
  have sz : Aᶜ.card + A.card = 2^E := by
    rw [Finset.card_compl_add_card,Fintype.card_fin]
  refine ⟨l.trans (congrArg (q*·) (by omega)),r,?_⟩
  rw [Book.total,l,r,← Nat.mul_add,sz]

/-- Complete a bill for the projection by paying for its complement.
This preserves the original height, factorization and error semantics. -/
theorem price_floor (A : Finset (Slot E)) (hE : 1 ≤ E) (hq : 4*E ≤ q)
    (r : Bill (E:=E) (diagonalOn A)) (div : Determinant.Divisible q r.G)
    (err : ∀ i j, |r.L i j| ≤ 1 / (2 : ℝ)^q) :
    q*A.card ≤ r.price q := by
  let u := assemble A (exactBill Aᶜ) r
  have accurate : Accurate u q := by
    change Determinant.Divisible q (0+r.G) ∧
      ∀ i j, |(0+r.L) i j| ≤ 1 / (2 : ℝ)^q
    rw [zero_add,zero_add]
    exact ⟨div,err⟩
  have h := total_lower u hE hq accurate
  change q*2^E ≤ (exactBill Aᶜ).price q + r.price q at h
  have full : Aᶜ.card + A.card = 2^E := by
    rw [Finset.card_compl_add_card,Fintype.card_fin]
  rw [charge_exact] at h
  have sum : q*Aᶜ.card + q*A.card = q*2^E := by rw [← Nat.mul_add, full]
  rw [← sum] at h
  exact Nat.le_of_add_le_add_left h

theorem tight (A : Finset (Slot E)) (hE : 1 ≤ E) (hq : 4*E ≤ q) :
    Accurate (partitionBook A) q ∧
    (partitionBook A).total q = q*2^E ∧
    ∀ u : Book E, Accurate u q → (partitionBook A).total q ≤ u.total q := by
  refine ⟨partition_ok A q,(bills A q).2.2,fun u hu => ?_⟩
  rw [(bills A q).2.2]
  exact total_lower u hE hq hu

theorem on_source (s : Weaving.Supply) {n : ℕ} (A : Finset (Slot (3*n))) (q : ℕ) :
    let u := joint s (partitionBook A)
    u.precise q ∧ u.run.F = 0 ∧ u.run.Zhat = diagonalOn A ∧
    u.first.price q = q*(2^(3*n)-A.card) ∧ u.second.price q = q*A.card ∧
    u.charge q = q*2^(3*n) :=
  ⟨partition_ok A q,(entries A).1,(entries A).2,bills A q⟩

end
end BarrierRoundTrip.LapPrice
#print axioms BarrierRoundTrip.LapPrice.bills
#print axioms BarrierRoundTrip.LapPrice.price_floor
#print axioms BarrierRoundTrip.LapPrice.tight
#print axioms BarrierRoundTrip.LapPrice.on_source
