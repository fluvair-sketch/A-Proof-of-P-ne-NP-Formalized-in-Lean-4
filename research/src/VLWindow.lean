import PNP.Replay
import Mathlib.Tactic.FieldSimp

/-!
A sharper determinant window. Bound the sum of row *maxima*, not
the sum of all entries. For s ≤ 1/2, single-pivot elimination gives
1-s ≤ det(1-L) and (1-s) det(1-L) ≤ 1, with the second inequality
strict if at least one positive row allowance is used.
-/
namespace VerifierLift.Window
noncomputable section
open PNP Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Big (I : Type) := Unit ⊕ I
def top : Big I := .inl ()
def tail (i : I) : Big I := .inr i

def residual (L : Matrix (Big I) (Big I) ℝ) (a : ℝ) :=
  Matrix.of fun i j => L (tail i) (tail j) + L (tail i) top / a * L top (tail j)

theorem eliminate (L : Matrix (Big I) (Big I) ℝ) (a : ℝ)
    (ha : a = 1 - L top top) (nz : a ≠ 0) :
    (1-L).det = a * (1 - residual L a).det := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => a
  let B : Matrix Unit I ℝ := Matrix.of fun _ i => -L top (tail i)
  let C : Matrix I Unit ℝ := Matrix.of fun i _ => -(L (tail i) top / a)
  have eq : 1 - L =
      fromBlocks (1 : Matrix Unit Unit ℝ) 0 C 1 *
      fromBlocks A B 0 (1 - residual L a) := by
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero]
    ext (p|i) (r|j)
    · cases p; cases r
      simp [A,ha,top]
    · cases p
      simp [B,top,tail]
    · cases r
      simp [C,A,Matrix.mul_apply,top,tail,div_mul_cancel₀ _ nz]
    · simp [C,B,residual,Matrix.mul_apply,Matrix.one_apply,top,tail]
      ring
  rw [eq,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,det_one,det_unique A]
  simp [A]

/-- One entry of the error after taking a scalar Schur complement. -/
private theorem res_bound {s t a u v w : ℝ} (hs : 0 < s) (ht : 0 < t)
    (le : s < 1) (lo : 1-s ≤ a) (hu : |u| ≤ t) (hv : |v| ≤ t) (hw : |w| ≤ s) :
    |u + v/a*w| ≤ t/(1-s) := by
  have hp : 0 < 1-s := by linarith
  have ap := hp.trans_le lo
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos ap]
  have hdiv := div_le_div₀ ht.le hv hp lo
  refine (add_le_add hu (mul_le_mul hdiv hw (abs_nonneg _) (by positivity))).trans_eq ?_
  field_simp
  ring

private theorem combine {s t a d : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (le : s+t ≤ 1/2)
    (lo : 1-s ≤ a) (hi : a ≤ 1+s)
    (lower : 1 - t/(1-s) ≤ d) (upper : d * (1 - t/(1-s)) ≤ 1) :
    1 - (s+t) ≤ a*d ∧ a*d*(1-(s+t)) ≤ 1 ∧ a*d < 2 := by
  have p : 0 < 1-s := by linarith
  have ap := p.trans_le lo
  have eq : (1-s) * (1 - t/(1-s)) = 1 - (s+t) := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
    ring
  have sp : 0 < 1 - t/(1-s) := by
    have h : t/(1-s) < 1 := (div_lt_one p).mpr (by linarith)
    linarith
  have dp := sp.trans_le lower
  have hlt : a*d*(1-(s+t)) < 1 := by
    calc
      _ = (a*(1-s)) * (d*(1-t/(1-s))) := by rw [← eq];ring
      _ ≤ a*(1-s) := mul_le_of_le_one_right (by positivity) upper
      _ ≤ (1+s)*(1-s) := mul_le_mul_of_nonneg_right hi p.le
      _ < 1 := by nlinarith [mul_pos hs hs]
  refine ⟨eq.symm.trans_le (mul_le_mul lo lower sp.le ap.le),hlt.le,?_⟩
  have e := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-(s+t) by linarith)
    (mul_pos ap dp).le
  linarith

def Bound (L : Matrix I I ℝ) (e : I → ℝ) : Prop :=
  1 - ∑ i, e i ≤ (1 - L).det ∧
  (1 - L).det * (1 - ∑ i, e i) ≤ 1 ∧ (1 - L).det < 2

private theorem cons (L : Matrix (Big I) (Big I) ℝ) (e : Big I → ℝ)
    (pos : ∀ i, 0 < e i) (le : ∑ i, e i ≤ 1/2)
    (err : ∀ i j, |L i j| ≤ e i)
    (ih : ∀ (M : Matrix I I ℝ) (w : I → ℝ), (∀ i, 0 < w i) →
      (∑ i, w i) ≤ 1/2 → (∀ i j, |M i j| ≤ w i) → Bound M w) : Bound L e := by
  let s := e top
  let t := ∑ i : I, e (tail i)
  have sum : (∑ i, e i) = s+t := by
    rw [Fintype.sum_sum_type,Fintype.sum_unique]
    rfl
  rw [sum] at le
  have hs : 0 < s := pos _
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => (pos _).le
  let a := 1 - L top top
  have low : 1-s ≤ a := sub_le_sub_left (le_trans (le_abs_self _) (err _ _)) _
  have high : a ≤ 1+s := by
    have h : -s ≤ L top top := (abs_le.mp (err top top)).1
    unfold a
    linarith
  have p : 0 < 1 - s := by linarith
  let w := fun i : I => e (tail i) / (1-s)
  have sizes : (∑ i, w i) = t/(1-s) := by
    simp only [t,w,div_eq_mul_inv,Finset.sum_mul]
  have small : (∑ i, w i) ≤ 1/2 := by
    rw [sizes,div_le_iff₀ p];linarith
  have h := ih (residual L a) w (fun i => div_pos (pos _) p) small
    (fun i j => res_bound hs (pos _) (by linarith) low (err _ _) (err _ _) (err _ _))
  unfold Bound at h ⊢
  rw [sizes] at h
  rw [sum,eliminate L a rfl (p.trans_le low).ne']
  exact combine hs ht le low high h.1 h.2.1

private theorem by_size (n : ℕ) : ∀ (I : Type) [Fintype I] [DecidableEq I],
    Fintype.card I = n → ∀ (L : Matrix I I ℝ) (e : I → ℝ),
      (∀ i, 0 < e i) → (∑ i, e i) ≤ 1/2 → (∀ i j, |L i j| ≤ e i) → Bound L e := by
  induction n with
  | zero =>
    intro I _ _ size L e _ _ _
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp size
    unfold Bound
    rw [Matrix.det_eq_one_of_card_eq_zero size]
    norm_num
  | succ n ih =>
    intro I _ _ size L e pos le err
    let g : Big (Fin n) ≃ I := Fintype.equivOfCardEq (by simp [Big,size,Nat.add_comm])
    have sum : (∑ i, (e ∘ g) i) = ∑ i, e i := Equiv.sum_comp g e
    have h := cons (L.submatrix g g) (e ∘ g) (fun i => pos _)
      (sum.trans_le le) (fun i j => err _ _) (ih (Fin n) (Fintype.card_fin _))
    have iden : 1 - (L.submatrix g g) = (1-L).submatrix g g := by
      ext i j
      simp [Matrix.one_apply,g.injective.eq_iff]
    unfold Bound at h ⊢
    rwa [sum,iden,Matrix.det_submatrix_equiv_self] at h

theorem window (L : Matrix I I ℝ) (e : I → ℝ)
    (pos : ∀ i, 0 < e i) (le : (∑ i, e i) ≤ 1/2)
    (err : ∀ i j, |L i j| ≤ e i) :
    0 < |(1-L).det| ∧ |(1-L).det| < 2 := by
  obtain ⟨h,_,hi⟩ := by_size _ I rfl L e pos le err
  have p : 0 < (1-L).det := by linarith
  rwa [abs_of_pos p,and_iff_right p]

theorem uniform (L : Matrix I I ℝ) {e : ℝ} (p : 0 < e)
    (le : (Fintype.card I : ℝ)*e ≤ 1/2) (err : ∀ i j, |L i j| ≤ e) :
    0 < |(1-L).det| ∧ |(1-L).det| < 2 :=
  window L (fun _ => e) (fun _ => p)
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];exact le) err

end
end VerifierLift.Window
