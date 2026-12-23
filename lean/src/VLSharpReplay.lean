import VLWindow
import PNP.ArithmeticTransfer
import DefectNineteen
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Reuse the original books and matrix theorem with the stronger
window. The strict release criterion in PNP is not changed. -/
namespace VerifierLift.Window
noncomputable section
open PNP PNP.Replay
open scoped Classical
variable {E q n : ℕ}

theorem size (E : ℕ) (hq : E+1 ≤ q) :
    (Fintype.card (Slot E) : ℝ) * (1 / (2:ℝ)^q) ≤ 1/2 := by
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) hq

/-- The algebraic assembly here follows PNP.Replay.total_lower.
Only the analytic argument changes; all original fields are kept. -/
theorem total (u : Book E) (hq : E+1 ≤ q) (ha : Accurate u q) :
    q*2^E ≤ u.total q := by
  let pieces : (Fin u.first.count ⊕ Fin u.second.count) → Piece E :=
    Sum.elim u.first.parts u.second.parts
  let C := fun i => (pieces i).matrix
  let b := fun i => (pieces i).height
  have eq : (1 : Square E) = (∑ i, C i) + (u.first.G + u.second.G) +
      (u.first.L + u.second.L) := by
    refine (diagonal u.run).symm.trans ?_
    refine (congrArg₂ (· + ·) u.first.identity u.second.identity).trans ?_
    rw [Fintype.sum_sum_type]
    dsimp only [C, pieces, Sum.elim_inl, Sum.elim_inr]
    ac_rfl
  obtain ⟨hp,hs⟩ := uniform _ (by positivity : (0:ℝ) < 1/2^q) (size E hq) ha.2
  have h := WeightedDet.bound q b C _ _ (fun i => (pieces i).clears) ha.1 eq hp hs
  rw [Fintype.card_fin] at h
  have cap : (∑ i, (q + b i) * (C i).rank) ≤
      ∑ i, (q + b i) * (pieces i).width :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (pieces i).rank_cap
  apply h.trans
  refine cap.trans ?_
  rw [Fintype.sum_sum_type]
  exact le_refl _

theorem joint {s : Weaving.Supply} (u : ArithmeticTransfer.Joint s n)
    (hq : 3*n+1 ≤ q) (precise : u.precise q) : q*2^(3*n) ≤ u.charge q :=
  total u.toBook hq precise

/-- Below E+1 the determinant window itself is no longer guaranteed.
This does not assert a cheap arithmetic decomposition at q=E. -/
theorem edge (E : ℕ) :
    ∃ L : Square E, (∀ i j, |L i j| ≤ 1 / (2:ℝ)^E) ∧ (1-L).det = 0 := by
  let L : Square E := Matrix.of fun _ _ => 1/(2:ℝ)^E
  refine ⟨L,fun i j => (abs_of_pos (by positivity : 0 < 1/(2:ℝ)^E)).le,?_⟩
  have step : L.mulVec (fun _ => 1) = fun _ => 1 := by
    funext i
    simp only [L,Matrix.mulVec,dotProduct,Matrix.of_apply,mul_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_div_assoc,mul_one,div_self (by positivity)]
  have vanish : (1-L).mulVec (fun _ => 1) = 0 := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,step,sub_self]
  by_contra ne
  have e := Matrix.eq_zero_of_mulVec_eq_zero ne vanish
  exact one_ne_zero (congrFun e (⟨0,by positivity⟩ : Slot E))

theorem twenty {α : Type} [Fintype α] (hq : 6 ≤ q)
    (b : α → ℕ) (C : α → DefectTensor.Sq DefectTensor.Site) (G L : DefectTensor.Sq DefectTensor.Site)
    (clear : ∀ i, Determinant.Dyadic (b i) (C i)) (big : Determinant.Divisible q G)
    (small : ∀ i j, |L i j| ≤ 1 / (2:ℝ)^q) (eq : 1 = (∑ i, C i) + G + L) :
    q*20 ≤ ∑ i, (q + b i) * (C i).rank := by
  have dim : Fintype.card DefectTensor.Site = 20 := by simp [DefectTensor.Site]
  have hw : (Fintype.card DefectTensor.Site : ℝ) * (1 / (2:ℝ)^q) ≤ 1/2 := by
    rw [dim,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact le_trans (by norm_num : ((20:ℕ):ℝ)*2 ≤ 2^6) (pow_le_pow_right₀ (by norm_num) hq)
  have w := uniform L (by positivity) hw small
  rw [← dim]
  exact WeightedDet.bound q b C G L clear big eq w.1 w.2

end
end VerifierLift.Window
