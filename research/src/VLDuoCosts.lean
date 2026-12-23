import VLDuoFactors

/-!
In the first branch the two heights are h,q. In the second they
are q,h. With locked totals both rank-one corrections cost h extra.
-/
namespace VerifierLift.Duo.Plan
noncomputable section
open scoped Classical
open PNP Replay Fraction
open Residue (Clear)
open Signal (I w)
variable {q t d h : ℕ} (p : Plan q t d h)

theorem leftHeight (l : Bool) : height h (p.leftCol l) :=
  (frac p.den (active0 l q)).sub ((times (int_alpha _ _) (axis0 _)).raise (Nat.zero_le _))

theorem rightHeight (l : Bool) : height 0 (p.rightCol l) :=
  (active0 _ _).add (times (int_lambda _ _) (axis0 _))

theorem leftLocked : height 0 (p.leftRow true) :=
  (times (int_lambda _ _) row_low).sub (rho0 _)

theorem rightLocked : height h (p.rightRow true) :=
  ((times (int_alpha _ _) row_low).raise (Nat.zero_le _)).add (frac p.den (rho0 _))

theorem leftFirst (e : p.mode=false) : height 0 (p.leftRow false) := by
  rw [leftRow,e,lambda,ite_eq_right (by decide),zero_smul,zero_sub]
  have a := (rho0 false).scale (-1)
  simpa using a

theorem rightFirst (le : h≤q) : height q (p.rightRow false) :=
  (times (int_alpha _ _) (row_height _ _)).add ((frac p.den (rho0 _)).raise le)

theorem leftOther (e : p.mode=true) (le : h≤q) : height (q-h) (p.leftRow false) := by
  have c : height (q-h) ((2:ℝ)^h • basisRow false q) := by
    intro i
    rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,← pow_add,Nat.sub_add_cancel le]
    exact row_height _ _ i
  rw [leftRow,e,lambda,ite_eq_left rfl]
  exact c.sub ((rho0 _).raise (Nat.zero_le _))

theorem rightOther (e : p.mode=true) : height h (p.rightRow false) := by
  have den : denomin h ((d:ℝ)*tiny q) := by
    obtain ⟨v,z⟩ := p.multiple e
    have a : (2:ℝ)^h*d = (2:ℝ)^q*v := by exact_mod_cast z
    refine ⟨v,?_⟩
    rw [← mul_assoc,a,mul_right_comm,cancel,one_mul,Int.cast_natCast]
  have f : height h ((d:ℝ) • basisRow false q) := by
    change height h ((d:ℝ) • (Fraction.e (0:I)+tiny q • Fraction.e 3))
    rw [smul_add,smul_smul]
    have hu : integral (d:ℝ) := ⟨d,by simp⟩
    exact ((times hu (integer _)).raise (Nat.zero_le _)).add (frac den (integer _))
  unfold rightRow
  rw [alpha,e,ite_eq_left rfl]
  exact f.add (frac p.den (rho0 _))

theorem quotes_locked :
    quote q (p.X true) (q*62+(q+h)) ∧ quote q (p.Y true) (q+h) := by
  have a := (core_cost p.mode q).add (cost_one (p.leftHeight true) p.leftLocked q)
  have b := cost_one (p.rightHeight true) p.rightLocked q
  rw [Nat.zero_add] at b
  exact ⟨a,b⟩

theorem quotes_free (le : h≤q) :
    ∃ x y : ℕ, quote q (p.X false) x ∧ quote q (p.Y false) y ∧ x+y=q*64+h := by
  cases e : p.mode with
  | false =>
    have a := (free_cost p.mode q).add (cost_one (p.leftHeight false) (p.leftFirst e) q)
    have b := cost_one (p.rightHeight false) (p.rightFirst le) q
    exact ⟨_,_,a,b,by omega⟩
  | true =>
    have a := (free_cost p.mode q).add (cost_one (p.leftHeight false) (p.leftOther e le) q)
    have b := cost_one (p.rightHeight false) (p.rightOther e) q
    exact ⟨_,_,a,b,by omega⟩

end
end VerifierLift.Duo.Plan
