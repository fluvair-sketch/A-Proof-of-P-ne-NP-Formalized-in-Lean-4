import PNP.ArithmeticTransfer

/-!
Turn complementary integer matrices into actual two-sided rectangular
factorizations in PNP.Replay. No assumption about a compilation from P.
-/
namespace VerifierLift.Books
noncomputable section
open PNP Replay Determinant
variable {I : Type} [Fintype I] {E : ℕ}

theorem factors (M : Matrix I I ℝ) :
    ∃ (L : Matrix I (Fin M.rank) ℝ) (R : Matrix (Fin M.rank) I ℝ), L * R = M := by
  classical
  let V := Submodule.span ℝ (Set.range M.col)
  let b := Module.finBasis ℝ V
  let v (j : I) : V := ⟨M.col j,Submodule.subset_span (Set.mem_range_self j)⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  refine ⟨Matrix.of (fun i k => (b k).val i),Matrix.of (fun k j => b.repr (v j) k),?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have h := congrArg (fun w : V => w.val i) (b.sum_repr (v j))
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.mk_smul_mk,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

def pay {M : Square E} (h : Dyadic 0 M) : Bill (E:=E) M :=
  let L := (factors M).choose
  let R := (factors M).choose_spec.choose
  have eq : L * R = M := (factors M).choose_spec.choose_spec
  { count := 1
    parts := fun _ => ⟨M.rank,0,L,R,by rw [eq];exact h⟩
    G := 0
    L := 0
    identity := by
      change M = (∑ _ : Fin 1, L * R) + 0 + 0
      rw [Fin.sum_univ_one,eq,add_zero,add_zero] }

theorem price {M : Square E} (h : Dyadic 0 M) (q : ℕ) :
    (pay h).price q = q * M.rank := by
  change (∑ _ : Fin 1, (q+0)*M.rank) = _
  rw [Fin.sum_univ_one,add_zero]

def history (Z : Square E) : Run E :=
  ⟨⟨0,fun _ => 0⟩,⟨1,fun _ => Z⟩⟩

theorem run_zero (Z : Square E) : (history Z).F = 0 := by
  simp [Run.F,history,History.value]

theorem run_fast (Z : Square E) : (history Z).Zhat = Z := by
  change (∑ _ : Fin 1, Z) = _
  rw [Fin.sum_univ_one]

theorem settle (Z : Square E) (left : Dyadic 0 (1-Z)) (right : Dyadic 0 Z) :
    ∃ u : Book E, u.run.F = 0 ∧ u.run.Zhat = Z ∧
      u.first.G = 0 ∧ u.second.G = 0 ∧ u.first.L = 0 ∧ u.second.L = 0 ∧
      ∀ q, Accurate u q ∧ u.first.price q = q * (1-Z).rank ∧ u.second.price q = q * Z.rank := by
  have l : (history Z).Z - (history Z).Zhat = 1 - Z := by
    change 1 + (history Z).F - (history Z).Zhat = _
    rw [run_zero,run_fast,add_zero]
  have r : (history Z).Zhat - (history Z).F = Z := by rw [run_fast,run_zero,sub_zero]
  have a : Dyadic 0 ((history Z).Z - (history Z).Zhat) := by rw [l]; exact left
  have b : Dyadic 0 ((history Z).Zhat - (history Z).F) := by rw [r]; exact right
  refine ⟨⟨history Z,pay a,pay b⟩,run_zero Z,run_fast Z,rfl,rfl,rfl,rfl,fun q => ?_⟩
  refine ⟨?_,(price a q).trans (by rw [l]),(price b q).trans (by rw [r])⟩
  constructor
  · intro i j
    exact ⟨0,by simp [pay]⟩
  · intro i j
    change |((0 : Square E) + 0) i j| ≤ _
    rw [add_zero,Matrix.zero_apply,abs_zero]
    positivity

end
end VerifierLift.Books
