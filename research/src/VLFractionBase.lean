import VLFractionFrame

/-!
Remove the directions to be reinserted with a dyadic price.
The unchanged large block is charged by actual rank. A short
matrix of integer kernel vectors certifies its rank upper bound.
-/
namespace VerifierLift.Fraction.Frame
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {R : Type} [DecidableEq R] [Fintype R] {E q : ℕ}
  (F : Frame E R) {i : R} {T S : Finset R}

def core (T : Finset R) (i : R) (S : Finset R) :=
  1-F.rest T-vecMulVec (F.w i) (F.l i)-F.remove S

theorem core_integer (T : Finset R) (i : R) (S : Finset R) : Clear 0 (F.core T i S) :=
  ((unit_clear.minus (F.integral _)).minus (dyad (F.w0 _) (F.l0 _))).minus (F.v_integral S)

theorem killW (T : Finset R) (i : R) (S : Finset R) : F.core T i S *ᵥ F.w i=0 := by
  rw [core,sub_mulVec,sub_mulVec,sub_mulVec,one_mulVec,rest,F.left_zero,
    outer,F.lw,ite_eq_left rfl,one_smul,F.v_left_zero,sub_zero,sub_zero,sub_self]

theorem killV (i : R) (sub : S⊆T) (j : ↥S) : F.core T i S *ᵥ F.v j.val=0 := by
  have off : j.val∉Finset.univ\T :=
    fun x => (Finset.mem_sdiff.mp x).2 (sub j.property)
  rw [core,sub_mulVec,sub_mulVec,sub_mulVec,one_mulVec,rest,F.right_zero off,
    outer,F.lv,zero_smul,F.v_fixed j.property,sub_zero,sub_zero,sub_self]

def cols (i : R) (S : Finset R) : Matrix (Slot E) (Unit ⊕ ↥S) ℝ :=
  Matrix.of fun j t => Sum.elim (fun _ => F.w i j) (fun k : ↥S => F.v k.val j) t

def rows (i : R) (S : Finset R) : Matrix (Unit ⊕ ↥S) (Slot E) ℝ :=
  Matrix.of (Sum.elim (fun _ => F.l i) (fun k : ↥S => F.h k.val))

omit [Fintype R] in
theorem inverse (i : R) (S : Finset R) : F.rows i S * F.cols i S=1 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.one_apply]
  rcases x with ⟨⟩|s <;> rcases y with ⟨⟩|t
  · exact (F.lw i i).trans (by simp)
  · exact (F.lv i t.val).trans (by simp)
  · exact (F.hw s.val i).trans (by simp)
  · exact (F.hv s.val t.val).trans (by simp)

theorem cost_core (q : ℕ) (i : R) (sub : S⊆T) :
    quote q (F.core T i S) (q*(2^E-(1+S.card))) := by
  have kill : F.core T i S * F.cols i S=0 := by
    ext k t
    rw [Matrix.mul_apply,Matrix.zero_apply]
    rcases t with _|a
    · exact congrFun (F.killW T i S) k
    · exact congrFun (F.killV i sub a) k
  have lo := Matrix.rank_mul_le_right (F.rows i S) (F.cols i S)
  rw [F.inverse,Matrix.rank_one,Fintype.card_sum,Fintype.card_coe,Fintype.card_unit] at lo
  have hi := Matrix.rank_add_rank_le_card_of_mul_eq_zero kill
  rw [Fintype.card_fin] at hi
  exact exact_quote (r:=2^E-(1+S.card)) (F.core_integer T i S) (by omega) q

theorem cost_rest (q : ℕ) (T : Finset R) :
    quote q (F.rest T) (q*(Fintype.card R-T.card)) :=
  exact_quote (F.integral _) (F.rank T) q

theorem kept_whole (t : Run E) (same : DefectBill.change t=F.total)
    (T : Finset R) :
    ∃ u : Book E, u.run=t ∧ u.first.L+u.second.L=0 ∧
      ∀ q, Accurate u q ∧ Retains u q T.card ∧
        u.total q≤q*(2^E+(Fintype.card R-T.card)) := by
  have sq : F.rest T * F.rest T=0 := by
    unfold rest
    rw [part,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_vecMulVec]
    have z := F.left_zero (Finset.univ\T) j
    unfold part at z
    rw [z];ext;simp [vecMulVec_apply]
  have x : Clear 0 (DefectBill.change t) := by rw [same];exact F.integral _
  have lim : (DefectBill.change t-F.rest T).rank≤T.card := by
    rw [same,F.decompose T,add_sub_cancel_left]
    exact rank_sum _ _ _
  obtain ⟨u,e,l,r,_,_,ok⟩ := attainable t (F.rest T) sq (F.integral _) x lim
  refine ⟨u,e,by rw [l,r,add_zero],fun q => ?_⟩
  obtain ⟨a,b,_,_,c⟩ := ok q
  exact ⟨a,b,c.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (F.rank _)))⟩

end
end VerifierLift.Fraction.Frame
