import VLIntegralSupport

/-!
The zero-precision part of each price pays for all denominators.
When that part is below q in total, the small error on the sum
vanishes automatically under the original accuracy rule.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open LinearMap PNP Replay Residue
variable {q h E : ℕ} {A : Square E}

theorem charge (b : Replay.Bill (E:=E) A) (q : ℕ) :
    q*(paid b).rank+b.price 0 ≤ b.price q := by
  have r := Nat.mul_le_mul_left q (Determinant.rank_sum_le
    (fun i => (b.parts i).matrix) Finset.univ)
  rw [Finset.mul_sum] at r
  refine (Nat.add_le_add r le_rfl).trans ?_
  rw [Replay.Bill.price,Replay.Bill.price,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [zero_add,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left q (b.parts i).rank_cap) le_rfl

theorem clear_paid (b : Replay.Bill (E:=E) A) : Clear (b.price 0) (paid b) := by
  have item (i : Fin b.count) :
      Clear ((0+(b.parts i).height)*(b.parts i).width) (b.parts i).matrix := by
    let z := b.parts i
    by_cases empty : z.width=0
    · have zero := DefectBill.zero_rank z.matrix |>.mp (Nat.eq_zero_of_le_zero
        (z.rank_cap.trans_eq empty))
      change Clear _ z.matrix
      rw [zero]
      exact fun _ _ => ⟨0,by simp⟩
    · have le : z.height≤(0+z.height)*z.width := by
        rw [zero_add]
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero empty)
      have c : Clear z.height z.matrix := z.clears
      exact (Nat.sub_add_cancel le) ▸ c.plus ((0+z.height)*z.width-z.height)
  unfold paid Replay.Bill.price
  generalize (Finset.univ : Finset (Fin b.count))=S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact fun _ _ => ⟨0,by simp⟩
  | insert i S ne ih =>
    rw [Finset.sum_insert ne,Finset.sum_insert ne,add_comm ((b.parts i).matrix),
      ← sub_neg_eq_add]
    exact ih.minus (item i).neg

theorem sum (u : Book E) :
    1=paid u.first+paid u.second+(u.first.G+u.second.G)+(u.first.L+u.second.L) := by
  refine (diagonal u.run).symm.trans
    ((congrArg₂ (·+·) u.first.identity u.second.identity).trans ?_)
  unfold paid;abel

theorem must_vanish (c : Clear h A) (small : ∀ i j, |A i j|≤1/2^q) (lt : h<q) : A=0 := by
  ext i j
  obtain ⟨z,e⟩ := c i j
  have pos := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) lt
  have t : |(z:ℝ)|<1 := by
    rw [← e,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^h)]
    refine (mul_le_mul_of_nonneg_left (small i j) (by positivity)).trans_lt ?_
    rw [← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    exact pos
  have eq : z=0 := by
    have h₁ : (-1:ℤ)<z := by exact_mod_cast (abs_lt.mp t).1
    have h₂ : z<(1:ℤ) := by exact_mod_cast (abs_lt.mp t).2
    omega
  rw [eq,Int.cast_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem exact_sum (u : Book E) (a : Accurate u q) (short : u.total 0<q) :
    u.first.L+u.second.L=0 := by
  let P := paid u.first+paid u.second
  let G := u.first.G+u.second.G
  have p : Clear (u.total 0) P := by
    rw [show P=paid u.second- -paid u.first by unfold P;abel]
    exact (clear_paid u.second).minus (clear_paid u.first).neg
  have g : Clear 0 G := (big a.1).1
  have e : u.first.L+u.second.L=1-G-P := by
    have h : (1:Square E)=P+G+(u.first.L+u.second.L) := sum u
    rw [h];abel
  apply must_vanish _ a.2 short
  rw [e]
  simpa only [zero_add,add_zero] using (unit_clear.minus g).minus p

theorem covers_all (u : Book E) (a : Accurate u q)
    (z : u.first.L+u.second.L=0) :
    integers (Slot E) q ≤ image q (paid u.first)⊔image q (paid u.second) := by
  have h := sum u
  rw [z,add_zero] at h
  have eq := congrArg (send q) h
  rw [one_send,add_send,(big a.1).2,add_zero,add_send] at eq
  rw [integers,eq]
  exact range_add_le _ _

end
end VerifierLift.Fraction
