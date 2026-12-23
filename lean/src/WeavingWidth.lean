import WeavingSharp

/-! The extra-bit conclusion for the actual two bills, with the original prices. -/
namespace WeavingPaper
open PNP PNP.Determinant PNP.Replay
noncomputable section
variable {E q : ℕ}

def width {A : Square E} (B : Bill (E:=E) A) := ∑ i, (B.parts i).width
def overhead {A : Square E} (B : Bill (E:=E) A) :=
  ∑ i, (B.parts i).height * (B.parts i).width

theorem price_split {A : Square E} (B : Bill (E:=E) A) (q : ℕ) :
    B.price q = q * width B + overhead B := by
  simp only [Bill.price,width,overhead,add_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem zero_heights {A : Square E} (B : Bill (E:=E) A) (zero : overhead B=0)
    (i : Fin B.count) (nonempty : 0 < (B.parts i).width) : (B.parts i).height=0 := by
  have le := Finset.single_le_sum (f:=fun j => (B.parts j).height * (B.parts j).width)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero (le.trans zero.le))).resolve_right nonempty.ne'

theorem full_width {β : Type} [Fintype β] (p : β → Piece E)
    {G : Square E} (hG : Divisible q G)
    (eq : (1 : Square E) = (∑ i, (p i).matrix)+G) (pos : 0 < q) :
    2^E ≤ ∑ i, (p i).width := by
  have clear : Dyadic 0 (∑ i, (p i).matrix) := by
    rw [eq_sub_iff_add_eq.mpr eq.symm]
    intro i j
    obtain ⟨z,hz⟩ := hG i j
    by_cases same : i=j
    · subst j
      exact ⟨1-(2:ℤ)^q*z, by simp [hz]⟩
    exact ⟨0-(2:ℤ)^q*z, by simp [hz,same]⟩
  have t := rank_height_of_decomposition (∑ i, (p i).matrix) G (0 : Square E)
    clear hG (by rw [add_zero]; exact eq) (by simp) (by simp)
  rw [Fintype.card_fin,add_zero] at t
  exact ((Nat.le_of_mul_le_mul_left t pos).trans (rank_sum_le _ _)).trans
    (Finset.sum_le_sum fun i _ => (p i).rank_cap)

/-- Equality plus a slightly better residual forces full total width.
    No strengthening of divisibility is made. -/
theorem rigidity (u : Book E) (hE : 1 ≤ E) (hq : 4*E ≤ q)
    (grid : Divisible q (u.first.G+u.second.G))
    {ε : ℝ} (nonneg : 0 ≤ ε)
    (small : ∀ i j, |(u.first.L+u.second.L) i j| ≤ ε)
    (analytic : ((2^E:ℕ):ℝ)^2 * ε ≤ 1/4)
    (strict : ((2:ℝ)^q + (2^E:ℕ)) * ε < 1)
    (price : u.total q ≤ q * 2^E) :
    u.first.L+u.second.L=0 ∧ width u.first+width u.second=2^E ∧
    overhead u.first=0 ∧ overhead u.second=0 ∧ u.total q=q*2^E := by
  let pieces : (Fin u.first.count ⊕ Fin u.second.count) → Piece E :=
    Sum.elim u.first.parts u.second.parts
  let C := fun i => (pieces i).matrix
  let b := fun i => (pieces i).height
  have eq : (1 : Square E) = (∑ i, C i) + (u.first.G + u.second.G) +
      (u.first.L + u.second.L) := by
    refine (diagonal u.run).symm.trans ?_
    refine congrArg₂ (· + ·) u.first.identity u.second.identity |>.trans ?_
    rw [Fintype.sum_sum_type]
    dsimp only [C,pieces,Sum.elim_inl,Sum.elim_inr]
    ac_rfl
  have cap : (∑ i, (q+b i)*(C i).rank) ≤ q * Fintype.card (Slot E) := by
    rw [Fintype.card_fin]
    apply le_trans _ price
    have bound : (∑ i, (q+b i)*(C i).rank) ≤ ∑ i, (q+b i)*(pieces i).width :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (pieces i).rank_cap
    refine bound.trans ?_
    rw [Fintype.sum_sum_type]
    exact le_rfl
  have zero := Lattice.strict_window (fun i => (pieces i).clears)
    (b:=b) (C:=C) cap grid eq nonneg small
    (by rw [Fintype.card_fin]; exact analytic) (by rw [Fintype.card_fin]; exact strict)
  rw [zero,add_zero] at eq
  have pos : 0 < q := by omega
  have low : 2^E ≤ width u.first+width u.second := by
    have h := full_width pieces grid eq pos
    rw [Fintype.sum_sum_type] at h
    exact h
  have hi := price
  rw [Book.total,price_split,price_split,add_add_add_comm,← Nat.mul_add] at hi
  have up := Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) hi) pos
  have exactW := le_antisymm up low
  rw [exactW] at hi
  have a : overhead u.first = 0 := by omega
  have b' : overhead u.second = 0 := by omega
  refine ⟨zero,exactW,a,b',?_⟩
  rw [Book.total,price_split,price_split,a,b',add_zero,add_zero,← Nat.mul_add,exactW]

theorem extra_bit (u : Book E) (hE : 1 ≤ E) (hq : 4*E ≤ q)
    (grid : Divisible q (u.first.G+u.second.G))
    (small : ∀ i j, |(u.first.L+u.second.L) i j| ≤ 1/(2:ℝ)^(q+1))
    (price : u.total q ≤ q * 2^E) :
    u.first.L+u.second.L=0 ∧ width u.first+width u.second=2^E ∧
    overhead u.first=0 ∧ overhead u.second=0 ∧ u.total q=q*2^E := by
  apply rigidity u hE hq grid (by positivity) small _ _ price
  · simpa only [Slot,Fintype.card_fin] using
      (PNP.Replay.window (q:=q+1) hE (by omega))
  · rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul,
        pow_succ, Nat.cast_pow, Nat.cast_ofNat]
    linarith [pow_lt_pow_right₀ (show (1:ℝ) < 2 by norm_num) (show E < q by omega)]

end
end WeavingPaper
