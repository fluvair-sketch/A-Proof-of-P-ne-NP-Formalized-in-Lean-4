import KoszulPrice

/-!
Keep the identity and the first-coordinate projector fixed. On a
marked pair the third slice exchanges its two positions. All candidate
slices, marked or not, are permutation matrices.
-/
namespace VerifierLift
noncomputable section
open PNP
variable {D H W I : Type}

def head : Port D H → Prop
  | .inl _ => False
  | .inr (_,s) => s = false

def exchange : Port D H → Port D H
  | .inl d => .inl d
  | .inr (h,s) => .inr (h,!s)

theorem exchange_twice (i : Port D H) : exchange (exchange i) = i := by
  rcases i with d|⟨h,s⟩ <;> simp [exchange]

variable [DecidableEq D] [DecidableEq H]

def pin (D H : Type) [DecidableEq D] [DecidableEq H] :
    Matrix (Port D H) (Port D H) ℝ := by
  classical
  exact Matrix.of fun i j => if i = j ∧ head i then 1 else 0

def swapM (D H : Type) [DecidableEq D] [DecidableEq H] :
    Matrix (Port D H) (Port D H) ℝ :=
  Matrix.of fun i j => if exchange i = j then 1 else 0

theorem swap_square [Fintype D] [Fintype H] :
    swapM D H * swapM D H = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (exchange i)]
  · simp [swapM,exchange_twice,Matrix.one_apply]
  · intro k _ ne
    simp [swapM,Ne.symm ne]
  · simp

theorem rank_swap [Fintype D] [Fintype H] :
    (swapM D H).rank = Fintype.card (Port D H) := by
  have lo := Matrix.rank_mul_le_right (swapM D H) (swapM D H)
  rw [swap_square,Matrix.rank_one] at lo
  exact le_antisymm (Matrix.rank_le_card_width _) lo

set_option maxHeartbeats 4000000 in
/-- Explicit verification of the unimodular minor. Distinct labels
never interact in the target, even though summands can mix them. -/
theorem corrected {T : Tensor (Port D H) W} {a b c : W}
    (ha : T a = 1) (hb : T b = pin D H) (hc : T c = swapM D H) :
    mapM a b c T = 1 := by
  classical
  ext i j
  rw [mapM_apply,liftM,Matrix.of_apply, Matrix.one_apply]
  rcases i with ⟨d,s⟩|⟨h,k⟩ <;> rcases j with ⟨d',t⟩|⟨h',l⟩
  · cases s <;> cases t <;> simp [fixRows,raw,cell,layer,address,ha,Matrix.one_apply]
  · cases s <;> fin_cases l <;>
      norm_num [fixRows,raw,cell,layer,address,ha,hb,hc,pin,swapM,exchange,head,Matrix.one_apply]
  · cases t <;> fin_cases k <;>
      norm_num [fixRows,raw,cell,layer,address,ha,hb,hc,pin,swapM,exchange,head,Matrix.one_apply]
  · by_cases same : h = h'
    · subst h'
      fin_cases k <;> fin_cases l <;>
        norm_num [fixRows,raw,cell,layer,address,ha,hb,hc,pin,swapM,exchange,head,Matrix.one_apply]
    · fin_cases k <;> fin_cases l <;>
        norm_num [fixRows,raw,cell,layer,address,ha,hb,hc,pin,swapM,exchange,head,Matrix.one_apply,same]

variable [Fintype D] [Fintype H]

omit [DecidableEq D] [DecidableEq H] in
theorem rows_size : Fintype.card (Rows D H) =
    2 * (Fintype.card (Port D H) + Fintype.card H) := by
  simp only [Rows,Port,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem active_width {T : Tensor (Port D H) W} {a b c : W}
    (ha : T a = 1) (hb : T b = pin D H) (hc : T c = swapM D H)
    {r : ℕ} (fac : Width T r) :
    Fintype.card (Port D H) + Fintype.card H ≤ r := by
  have h := rank_lift a b c fac
  rw [corrected ha hb hc,Matrix.rank_one,rows_size] at h
  omega

theorem active_cost {T : Tensor (Port D H) W} {a b c : W}
    (ha : T a = 1) (hb : T b = pin D H) (hc : T c = swapM D H)
    {q : ℕ} (hw : (Fintype.card (Rows D H) : ℝ)^2 * (3 * (1/2^q)) ≤ 1/4)
    (u : Joint T) (hu : u.precise q) :
    q * (Fintype.card (Port D H) + Fintype.card H) ≤ u.cost q := by
  have h : q * Fintype.card (Rows D H) ≤ 2 * u.cost q :=
    (koszul a b c).lower (corrected ha hb hc) hw u hu
  rw [rows_size,mul_left_comm] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

end
end VerifierLift
