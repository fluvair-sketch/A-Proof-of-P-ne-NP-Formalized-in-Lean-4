import VLWindow
import SlotTensor

/-! Use the actual row amplification of the 40-row minor: passive
rows cost one unit of error and six active rows cost at most three.
Thus q ≥ 7 suffices. No claim about minimal precision for CP. -/
namespace VerifierLift
noncomputable section
open PNP
variable {I J W : Type} [Fintype J] [DecidableEq J] {T : Tensor I W} {q : ℕ}

/-- Same assembly as Test.lower, using row-dependent bounds. -/
theorem Test.row_lower (p : Test I W J) (hT : p.read T = 1)
    (u : Joint T) (hu : u.precise q) (e : J → ℝ) (pos : ∀ i, 0 < e i)
    (small : (∑ i, e i) ≤ 1/2)
    (err : ∀ i j, |p.read (u.first.L + u.second.L) i j| ≤ e i) :
    q * Fintype.card J ≤ p.scale * u.cost q := by
  let both : (Fin u.first.count ⊕ Fin u.second.count) → Piece I W :=
    Sum.elim u.first.parts u.second.parts
  let C := fun i => p.read (both i).val
  let b := fun i => (both i).height
  let G := u.first.G + u.second.G
  let L := u.first.L + u.second.L
  have orig : T = (∑ i, (both i).val) + G + L := by
    have h := congrArg₂ (· + ·) u.first.eq u.second.eq
    rw [sub_add_sub_cancel,add_sub_cancel_right] at h
    refine h.trans ?_
    rw [Fintype.sum_sum_type]
    dsimp only [G,L,both,Sum.elim_inl,Sum.elim_inr]
    ac_rfl
  have all : (1 : Matrix J J ℝ) = (∑ i, C i) + p.read G + p.read L := by
    have eq := congrArg p.read orig
    rw [hT,map_add,map_add,map_sum] at eq
    exact eq
  have clear (i) : Determinant.Dyadic (b i) (C i) := by
    intro j k
    obtain ⟨z,hz⟩ := p.grid (both i).clear j k
    rw [one_mul] at hz
    exact ⟨z,hz⟩
  have lattice : Determinant.Divisible q (p.read G) := by
    intro i j
    obtain ⟨z,hz⟩ := p.grid hu.1 i j
    rw [one_mul] at hz
    exact ⟨z,hz⟩
  have win := Window.window (p.read L) e pos small err
  have lo := WeightedDet.bound q b C _ _ clear lattice all win.1 win.2
  refine lo.trans ?_
  calc
    _ ≤ ∑ i, p.scale * ((q + (both i).height) * (both i).width) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (p.cap (both i).factors)
    _ = p.scale * u.cost q := by
      rw [← Finset.mul_sum,Fintype.sum_sum_type]
      rfl


abbrev Forty := Rows (Fin 17) Unit
def allowance (q : ℕ) : Forty → ℝ
  | .inl _ => 1 / 2^q
  | .inr _ => 3 * (1 / 2^q)

theorem total_allowance (hq : 7 ≤ q) : ∑ i, allowance q i ≤ 1/2 := by
  rw [Fintype.sum_sum_type]
  simp only [allowance,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_unit,Fintype.card_bool,nsmul_eq_mul]
  have t : (1:ℝ)/2^q ≤ 1/2^7 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hq)
  norm_num at t ⊢
  linarith only [t]

theorem row_bound (a b c : W) {L : Tensor Carrier W} (hL : Tiny (1/2^q) L)
    (i j : Forty) : |(mapM a b c L) i j| ≤ allowance q i := by
  rcases i with p|p
  · change |raw a b c L (.inl p) j| ≤ 1/2^q
    simp only [raw,Matrix.of_apply,cell]
    split_ifs <;> first | exact hL _ _ _ | rw [abs_zero];positivity |
      rw [abs_neg];exact hL _ _ _
  · exact lift_tiny _ _ _ (by positivity) hL _ _

theorem seven {U : Type} (V : U → Prop) (hq : 7 ≤ q) :
    IsLeast {k | Pay (tensor V) q k} (q * optimum V) := by
  constructor
  · obtain ⟨u,_,_,h⟩ := realize V
    exact ⟨u,(h q).1,(h q).2.2.2⟩
  rintro k ⟨u,good,rfl⟩
  unfold optimum flag
  split
  · next yes =>
      obtain ⟨w,hw⟩ := yes
      have one : mapM (.inl false) (.inl true) (.inr w) (tensor V) = 1 :=
        corrected rfl rfl (by simp [tensor,hw])
      have h : q*Fintype.card Forty ≤ 2 * u.cost q :=
        (koszul (.inl false) (.inl true) (.inr w)).row_lower one u good (allowance q)
          (by rintro (i|i) <;> simp only [allowance] <;> positivity) (total_allowance hq)
          (row_bound _ _ _ good.2)
      rw [size40] at h
      omega
  · have small : ∑ _i : Carrier, (1:ℝ)/2^q ≤ 1/2 := by
      rw [Finset.sum_const,Finset.card_univ,size19,nsmul_eq_mul,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact le_trans (by norm_num : ((19:ℕ):ℝ)*2 ≤ 2^7) (pow_le_pow_right₀ (by norm_num) hq)
    have h : q*Fintype.card Carrier ≤ 1 * u.cost q :=
      (single (I:=Carrier) (.inl false)).row_lower (T:=tensor V) rfl u good (fun _ => 1/2^q)
        (by intro;positivity) small (good.2 _)
    simpa only [size19,one_mul,add_zero] using h

end
end VerifierLift
