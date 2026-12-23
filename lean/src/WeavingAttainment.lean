import WeavingSpectrum

/-! Exact spectrum, with the small-error allowance set to 2^-(q+extra)
while the price and the aggregate large-error lattice still use q. -/
namespace WeavingPaper.Spectrum
open PNP PNP.Determinant PNP.Replay
noncomputable section
variable {E q : ℕ}

private def firstBill (q t : ℕ) (r : Run E) : Bill (E:=E) (r.Z-r.Zhat) where
  count := 1
  parts := fun _ => tail q E t
  G := (top E t).matrix + crop t (Column.high q E) + (r.F-r.Zhat)
  L := crop t (Column.low q E)
  identity := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,one_smul,Run.Z]
    rw [split q E t, Run.F]
    abel

private def secondBill (t : ℕ) (r : Run E) : Bill (E:=E) (r.Zhat-r.F) where
  count := 1
  parts := fun _ => top E t
  G := r.Zhat-r.F-(top E t).matrix
  L := 0
  identity := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
    abel

def pair (q t : ℕ) (r : Run E) : Book E := ⟨r,firstBill q t r,secondBill t r⟩

theorem sums (q t : ℕ) (r : Run E) :
    (pair q t r).first.G+(pair q t r).second.G=crop t (Column.high q E) ∧
    (pair q t r).first.L+(pair q t r).second.L=crop t (Column.low q E) := by
  constructor
  · change (top E t).matrix + crop t (Column.high q E) + (r.F-r.Zhat) +
      (r.Zhat-r.F-(top E t).matrix) = _
    abel
  exact add_zero _

theorem costs (q t : ℕ) (r : Run E) (valid : t < 2^E) :
    width (pair q t r).first + width (pair q t r).second=1+t ∧
    overhead (pair q t r).first+overhead (pair q t r).second=q*(2^E-(1+t)) ∧
    (pair q t r).total q=q*2^E := by
  have rank : width (pair q t r).first + width (pair q t r).second=1+t := by
    change (∑ _ : Fin 1, (1:ℕ)) + (∑ _ : Fin 1, t) = _
    simp
  have add : overhead (pair q t r).first+overhead (pair q t r).second=q*(2^E-(1+t)) := by
    change (∑ _ : Fin 1, q*(2^E-1-t)*1) + (∑ _ : Fin 1, 0*t) = _
    simp only [mul_one,zero_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul,add_zero]
    rw [Nat.sub_sub]
  refine ⟨rank,add,?_⟩
  rw [Book.total,price_split,price_split,add_add_add_comm,← Nat.mul_add,add,
    rank,← Nat.mul_add,Nat.add_sub_of_le (by omega : 1+t ≤ 2^E)]

def realises (r : Run E) (q extra w : ℕ) : Prop :=
  ∃ u : Book E, u.run=r ∧ Divisible q (u.first.G+u.second.G) ∧
    (∀ i j, |(u.first.L+u.second.L) i j| ≤ 1/(2:ℝ)^(q+extra)) ∧
    u.total q=q*2^E ∧ width u.first + width u.second=w

private theorem no_width {X : Square E} (B : Bill (E:=E) X) (z : width B=0) (q : ℕ) :
    B.price q=0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have le := Finset.single_le_sum (f:=fun j => (B.parts j).width)
    (fun _ _ => Nat.zero_le _) hi
  exact mul_eq_zero_of_right _ (Nat.eq_zero_of_le_zero (le.trans z.le))

theorem spectrum (r : Run E) (pos : 1 ≤ E) (large : 4*E ≤ q) (extra w : ℕ) :
    realises r q extra w ↔
      1 ≤ w ∧ w ≤ 2^E ∧ (extra=0 ∨ w=2^E) := by
  have qp : 0 < q := by omega
  constructor
  · rintro ⟨u,_,hg,hl,cost,widths⟩
    have ceiling : w ≤ 2^E := by
      rw [Book.total,price_split,price_split,add_add_add_comm,← Nat.mul_add,widths] at cost
      exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans cost.le) qp
    have floor : 1 ≤ w := by
      by_contra! small
      have a := no_width u.first (by omega) q
      have b := no_width u.second (by omega) q
      rw [Book.total,a,b,add_zero] at cost
      exact (Nat.mul_pos qp (Nat.two_pow_pos E)).ne cost
    refine ⟨floor,ceiling,?_⟩
    by_cases z : extra=0
    · exact .inl z
    have h (i j : Slot E) : |(u.first.L+u.second.L) i j| ≤ 1/(2:ℝ)^(q+1) :=
      (hl i j).trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    exact .inr (widths.symm.trans (extra_bit u pos large hg h cost.le).2.1)
  rintro ⟨lo,hi,mode⟩
  let t := w-1
  have valid : t < 2^E := by omega
  obtain ⟨a,_,b⟩ := costs q t r valid
  obtain ⟨hg,hl⟩ := sums q t r
  refine ⟨pair q t r,rfl,by rw [hg]; exact coarse q E t,?_,b,a.trans (by omega)⟩
  rw [hl]
  rcases mode with same | full
  · rw [same,Nat.add_zero]
    exact fine q t
  rw [show t=2^E-1 by omega,exact_top]
  intro i j
  rw [Matrix.zero_apply,abs_zero]
  positivity

end
end WeavingPaper.Spectrum
