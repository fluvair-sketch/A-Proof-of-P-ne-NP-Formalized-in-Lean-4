import PNP.Analytic
import PNP.WeightedDet

/-!
The two-bill arithmetic endpoint, for one fixed controller.  This section
uses actual real matrices, signed contributions and a separate dyadic height
per term.  No rank estimate or determinant inequality is a hypothesis here.
The semantic model below is a relaxation of a machine implementation: every
claimed implementation still has to supply the stated matrices at one scale.
-/
namespace PNP.Replay
noncomputable section
open PNP.Determinant (Dyadic Divisible)

abbrev Slot (E : ℕ) := Fin (2 ^ E)
abbrev Square (E : ℕ) := Matrix (Slot E) (Slot E) ℝ

/-- A finite ordered list of signed matrix contributions. Repeated terms count. -/
structure History (E : ℕ) where
  count : ℕ
  term : Fin count → Square E

def History.value {E : ℕ} (h : History E) : Square E := ∑ j, h.term j

/-- The one distinguished identity instruction is outside the replay list.
The original and the replacement are totals for the same two external ports. -/
structure Run (E : ℕ) where
  replay : History E
  fast : History E

def Run.F {E : ℕ} (u : Run E) : Square E := u.replay.value
def Run.Z {E : ℕ} (u : Run E) : Square E := 1 + u.replay.value
def Run.Zhat {E : ℕ} (u : Run E) : Square E := u.fast.value

theorem diagonal {E : ℕ} (u : Run E) :
    (u.Z - u.Zhat) + (u.Zhat - u.F) = (1 : Square E) := by
  rw [sub_add_sub_cancel, Run.Z, Run.F, add_sub_cancel_right]

/-- A rank upper bound is paid via an actual factorization. -/
structure Piece (E : ℕ) where
  width : ℕ
  height : ℕ
  left : Matrix (Slot E) (Fin width) ℝ
  right : Matrix (Fin width) (Slot E) ℝ
  clears : Dyadic height (left * right)

def Piece.matrix {E : ℕ} (p : Piece E) := p.left * p.right

theorem Piece.rank_cap {E : ℕ} (p : Piece E) : p.matrix.rank ≤ p.width :=
  (Matrix.rank_mul_le_left p.left p.right).trans (Matrix.rank_le_width p.left)

/-- No large/small error is discarded here. A separate check below is on the
*sum* of the two error matrices, as in the common-controller formulation. -/
structure Bill {E : ℕ} (A : Square E) where
  count : ℕ
  parts : Fin count → Piece E
  G : Square E
  L : Square E
  identity : A = (∑ i, (parts i).matrix) + G + L

def Bill.price {E : ℕ} {A : Square E} (B : Bill A) (q : ℕ) : ℕ :=
  ∑ i, (q + (B.parts i).height) * (B.parts i).width

/-- The dependent types prevent using a different fast table for the two bills. -/
structure Book (E : ℕ) where
  run : Run E
  first : Bill (E:=E) (run.Z - run.Zhat)
  second : Bill (E:=E) (run.Zhat - run.F)

def Book.total {E : ℕ} (u : Book E) (q : ℕ) : ℕ :=
  u.first.price q + u.second.price q

def Accurate {E : ℕ} (u : Book E) (q : ℕ) : Prop :=
  Divisible q (u.first.G + u.second.G) ∧
  ∀ i j, |(u.first.L + u.second.L) i j| ≤ 1 / (2 : ℝ)^q

theorem window {E q : ℕ} (hE : 1 ≤ E) (hq : 4*E ≤ q) :
    (Fintype.card (Slot E) : ℝ)^2 * (1 / (2 : ℝ)^q) ≤ 1/4 := by
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The weighted two-bill lower bound, without a uniform-height shortcut. -/
theorem total_lower {E q : ℕ} (u : Book E) (hE : 1 ≤ E) (hq : 4*E ≤ q)
    (ha : Accurate u q) : q * 2^E ≤ u.total q := by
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
  obtain ⟨hp,hs⟩ := Analytic.det_window _ ha.2 (window hE hq)
  have h := WeightedDet.bound q b C _ _ (fun i => (pieces i).clears) ha.1 eq hp hs
  rw [Fintype.card_fin] at h
  have cap : (∑ i, (q + b i) * (C i).rank) ≤
      ∑ i, (q + b i) * (pieces i).width :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (pieces i).rank_cap
  apply h.trans
  refine cap.trans ?_
  rw [Fintype.sum_sum_type]
  exact le_refl _

/-- The OPEN input sought upstream is a discount after *both* bills are
charged. This definition is not an assertion that a discount is achievable. -/
def StrictOpportunity : Prop :=
  ∃ (E q : ℕ) (u : Book E), 1 ≤ E ∧ 4 * E ≤ q ∧ Accurate u q ∧ u.total q < q * 2^E

theorem no_strict_opportunity : ¬ StrictOpportunity := by
  rintro ⟨E,q,u,hE,hq,ha,low⟩
  exact Nat.not_lt_of_ge (total_lower u hE hq ha) low

end
end PNP.Replay
