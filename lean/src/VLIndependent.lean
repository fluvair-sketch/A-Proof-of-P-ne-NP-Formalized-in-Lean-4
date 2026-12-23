import VLDualRows
import VLSharpReplay
import KoszulPrice

/-! A separate-error comparison, never substituted for Joint.precise.
The rank lower bound is stable for a bill with its own divisible and
small errors at q ≥ 2E+1, hence in the original range for E ≥ 1. -/
namespace VerifierLift.Orbit
noncomputable section
open scoped Classical
open PNP Replay
variable {I T : Type} [Fintype I]

def observe (r : T → I) (V : Matrix I T ℝ) : Sq I →+ Sq T where
  toFun M := M.submatrix r id * V
  map_zero' := by simp
  map_add' M N := Matrix.add_mul (M.submatrix r id) (N.submatrix r id) V

theorem observe_grid {r : T → I} {V : Matrix I T ℝ} (thin : ∀ i j, Thin (V i j))
    {s t : ℝ} {M : Sq I} (h : ∀ i j, Grid s t (M i j)) (i j : T) :
    Grid s t (observe r V M i j) := by
  change Grid s t ((M.submatrix r id * V) i j)
  rw [Matrix.mul_apply]
  have g (k : I) : Grid s t (M.submatrix r id i k * V k j) := by
    rcases thin k j with e|e|e
    · rw [e,mul_zero];exact grid_zero _ _
    · rw [e,mul_one];exact h _ _
    · rw [e,mul_neg_one];exact (h _ _).neg
  choose z hz using g
  exact ⟨∑ k, z k,by rw [Finset.mul_sum,Int.cast_sum,Finset.mul_sum];simp_rw [hz]⟩

theorem observe_err {r : T → I} {V : Matrix I T ℝ} (thin : ∀ i j, Thin (V i j))
    {e : ℝ} (pos : 0≤e) {M : Sq I} (h : ∀ i j, |M i j| ≤ e) (i j : T) :
    |observe r V M i j| ≤ (Fintype.card I:ℝ)*e := by
  change |(M.submatrix r id * V) i j| ≤ _
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have g (k : I) : |M.submatrix r id i k * V k j| ≤ e := by
    rcases thin k j with t|t|t
    · rw [t,mul_zero,abs_zero];exact pos
    · rw [t,mul_one];exact h _ _
    · rw [t,mul_neg_one,abs_neg];exact h _ _
  exact (Finset.sum_le_sum (fun k _ => g k)).trans_eq (by simp [nsmul_eq_mul])

variable {E q : ℕ} {A : Square E}

def Individual (B : Replay.Bill (E:=E) A) (q : ℕ) : Prop :=
  Determinant.Divisible q B.G ∧ ∀ i j, |B.L i j| ≤ 1/(2:ℝ)^q

def Separate (u : Book E) (q : ℕ) := Individual u.first q ∧ Individual u.second q

theorem automatic (u : Book E) (exact' : DefectBill.Exact u) (q : ℕ) : Separate u q := by
  have t {M : Square E} (b : Replay.Bill (E:=E) M) (g : b.G=0) (l : b.L=0) : Individual b q := by
    constructor
    · intro i j;exact ⟨0,by simp [g]⟩
    · intro i j;rw [l,Matrix.zero_apply,abs_zero];positivity
  obtain ⟨g,h,l,m⟩ := exact'
  exact ⟨t _ g l,t _ h m⟩

theorem robust (s : Slender A) (b : Replay.Bill (E:=E) A) (hq : 2*E+1 ≤ q)
    (ok : Individual b q) : q*A.rank ≤ b.price q := by
  obtain ⟨r,V,id',small⟩ := s
  let read := observe r V
  let h := fun i => (b.parts i).height
  let C := fun i => read (b.parts i).matrix
  have obs : read A=1 := id'
  have eq : 1=(∑ i, C i) + read b.G + read b.L := by
    have e := congrArg read b.identity
    rw [obs,map_add,map_add,map_sum] at e
    exact e
  have grids (i : Fin b.count) (a c : Slot E) : Grid (2^(h i)) 1 ((b.parts i).matrix a c) := by
    obtain ⟨z,v⟩ := (b.parts i).clears a c
    exact ⟨z,by rw [one_mul];exact v⟩
  have clear (i) : Determinant.Dyadic (h i) (C i) := by
    intro a c
    obtain ⟨z,v⟩ := observe_grid (r:=r) small (grids i) a c
    rw [one_mul] at v
    exact ⟨z,v⟩
  have big (a c : Slot E) : Grid 1 (2^q) (b.G a c) := by
    obtain ⟨z,v⟩ := ok.1 a c
    exact ⟨z,by rw [one_mul];exact v⟩
  have lattice : Determinant.Divisible q (read b.G) := by
    intro a c
    obtain ⟨z,v⟩ := observe_grid (r:=r) small big a c
    rw [one_mul] at v
    exact ⟨z,v⟩
  have err (i j) : |read b.L i j| ≤ (2:ℝ)^E*(1/2^q) := by
    have e := observe_err (r:=r) small (by positivity) ok.2 i j
    rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at e
    exact e
  have bound : (Fintype.card (Fin A.rank):ℝ)*((2:ℝ)^E*(1/(2:ℝ)^q)) ≤ 1/2 := by
    have cap : A.rank ≤ 2^E := (Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin _)
    rw [Fintype.card_fin,← mul_assoc,← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have cap' : (A.rank : ℝ) ≤ 2^E := by exact_mod_cast cap
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap' (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← pow_add,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have w := Window.uniform (read b.L) (by positivity) bound err
  have lo := WeightedDet.bound q h C _ _ clear lattice eq w.1 w.2
  rw [Fintype.card_fin] at lo
  refine lo.trans (Finset.sum_le_sum ?_)
  intro i _
  have cap : (C i).rank ≤ (b.parts i).width :=
    (Matrix.rank_mul_le_left _ V).trans
      ((Matrix.rank_submatrix_le _ r id).trans (b.parts i).rank_cap)
  exact Nat.mul_le_mul_left _ cap

end
end VerifierLift.Orbit
