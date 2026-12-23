import SlotTensor

/-!
Repeat the *same* 20-versus-19 switch on h disjoint pairs, with any
number of passive coordinates. Keep the actual corrected minor. Its
two complementary maps have ranks 2d+4h and 2h. No tensor direct-sum
additivity assumption is needed.
-/
namespace VerifierLift.Blocks
noncomputable section
open scoped Classical
open PNP
variable {D H : Type} [DecidableEq D] [DecidableEq H]

abbrev Mark := Choice Unit
def A : Mark := .inl false
def B : Mark := .inl true
def C : Mark := .inr ()

def panel (D H : Type) [DecidableEq D] [DecidableEq H] (p : Prop) :
    Tensor (Port D H) Mark
  | .inl false => 1
  | .inl true => pin D H
  | .inr _ => if p then swapM D H else 1

theorem original (p : Prop) :
    panel (Fin 17) Unit p = tensor (fun _ : Unit => p) := by
  funext w
  rcases w with (_|_)|u <;> rfl

def delta (h : H) : Port D H → ℝ
  | .inl _ => 0
  | .inr (k,t) => if h = k then (if t then -1 else 1) else 0

def minus : Mark → ℝ
  | .inl _ => 0
  | .inr _ => -1

theorem panel_grid (p : Prop) : OnGrid 1 1 (panel D H p) := by
  intro w i j
  rcases w with (_|_)|_
  · simp only [panel,Matrix.one_apply]
    split <;> first | exact grid_zero 1 1 | exact ⟨1,by simp⟩
  · simp only [panel,pin,Matrix.of_apply]
    split <;> first | exact grid_zero 1 1 | exact ⟨1,by simp⟩
  · by_cases hp : p
    · simp only [panel,ite_eq_left hp,swapM,Matrix.of_apply]
      split <;> first | exact grid_zero 1 1 | exact ⟨1,by simp⟩
    · simp only [panel,ite_eq_right hp,Matrix.one_apply]
      split <;> first | exact grid_zero 1 1 | exact ⟨1,by simp⟩

variable [Fintype D] [Fintype H]

theorem diag_width {I W : Type} [Fintype I] [DecidableEq I] (T : Tensor I W)
    (off : ∀ z i j, i ≠ j → T z i j = 0) : Width T (Fintype.card I) := by
  let e := fun (i j : I) => if i = j then (1:ℝ) else 0
  let c := fun (i : I) (z : W) => T z i i
  have eq : T = ∑ i, pureT (e i) (e i) (c i) := by
    funext z
    ext i j
    rw [Finset.sum_apply,Matrix.sum_apply,Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simp [pureT,e,c]
      · simp [pureT,e,c,h,off z i j h]
    · intro k _ ne
      simp [pureT,e,ne]
    · simp
  exact eq.symm ▸ width_indexed e e c

theorem idle_width : Width (panel D H False) (Fintype.card (Port D H)) := by
  apply diag_width
  intro w i j ne
  rcases w with (_|_)|_ <;> simp [panel,pin,ne]

omit [Fintype D] in
theorem diff_width : Width (panel D H True - panel D H False) (Fintype.card H) := by
  have eq : panel D H True - panel D H False =
      ∑ h : H, pureT (delta h) (delta h) minus := by
    funext z
    ext i j
    rw [Pi.sub_apply,Matrix.sub_apply,Finset.sum_apply,Matrix.sum_apply]
    rcases z with z|u
    · cases z <;> simp [panel,pureT,minus]
    rcases i with d|⟨h,s⟩
    · by_cases hj : (Sum.inl d : Port D H) = j
      · subst j
        simp [panel,swapM,exchange,pureT,delta]
      · simp [panel,swapM,exchange,Matrix.one_apply,pureT,delta,hj]
    rw [Finset.sum_eq_single h]
    · rcases j with d|⟨k,t⟩
      · simp [panel,swapM,exchange,pureT,delta]
      · by_cases he : h = k
        · subst k
          cases s <;> cases t <;>
            norm_num [panel,swapM,exchange,Matrix.one_apply,pureT,delta,minus]
        · simp [panel,swapM,exchange,pureT,delta,he]
    · intro h' _ ne
      simp [pureT,delta,ne]
    · simp
  exact eq.symm ▸ width_indexed delta delta (fun _ => minus)

def idle (D H : Type) [DecidableEq D] [DecidableEq H] :=
  mapM A B C (panel D H False)

omit [Fintype D] [Fintype H] in
theorem full : mapM A B C (panel D H True) = 1 :=
  corrected (by rfl) (by rfl) (by simp [C,panel])

omit [Fintype D] [Fintype H] in
theorem idle_integral : Determinant.Dyadic 0 (idle D H) := by
  intro i j
  obtain ⟨z,h⟩ := lift_grid A B C (panel_grid (D:=D) (H:=H) False) i j
  exact ⟨z,by simpa only [pow_zero,one_mul,idle] using h⟩

omit [Fintype D] [Fintype H] in
theorem complement_integral : Determinant.Dyadic 0 (1 - idle D H) := by
  intro i j
  obtain ⟨v,hv⟩ := idle_integral (D:=D) (H:=H) i j
  have eq : ∃ k : ℤ, (1 : Matrix (Rows D H) (Rows D H) ℝ) i j = (k:ℝ) := by
    by_cases e : i = j
    · exact ⟨1,by rw [Matrix.one_apply,ite_eq_left e,Int.cast_one]⟩
    · exact ⟨0,by rw [Matrix.one_apply,ite_eq_right e,Int.cast_zero]⟩
  obtain ⟨k,hk⟩ := eq
  exact ⟨k-v,by rw [Matrix.sub_apply,mul_sub,hk,hv,pow_zero,one_mul,Int.cast_sub]⟩

theorem ranks :
    (idle D H).rank = 2 * Fintype.card (Port D H) ∧
    (1 - idle D H).rank = 2 * Fintype.card H := by
  have low := rank_lift A B C (idle_width (D:=D) (H:=H))
  have rest := rank_lift A B C (diff_width (D:=D) (H:=H))
  rw [map_sub, full] at rest
  have total := Determinant.rank_add_le (idle D H) (1-idle D H)
  rw [add_sub_cancel, Matrix.rank_one, rows_size] at total
  unfold idle at *
  omega

end
end VerifierLift.Blocks
