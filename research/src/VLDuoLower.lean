import VLDuoOverlap

/-! Lower prices for two supported positions on the literal swap. -/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open PNP Replay Residue
open Signal (I delta)
variable {q h t c : ℕ} {u : Book 6}

theorem unrestricted (hq : 7≤q) (a : Accurate u q) (sm : 2^h≤Nat.card (overlap q u)) :
    q*64+h≤u.total q := by
  have w := Window.uniform (u.first.L+u.second.L) (by positivity : (0:ℝ)<1/2^q)
    (Window.size 6 hq) a.2
  have vol := covers (pay u.first q) (pay u.second q) a.1 (Fraction.sum u) w.1 w.2
  rw [size,Fintype.card_fin] at vol
  have b := Nat.mul_le_mul sm vol
  unfold overlap at b
  rw [sums,← pow_add,Nat.add_comm h] at b
  apply Fraction.exponents
  rw [Book.total,pow_add 2 (u.first.price q)]
  exact b.trans (Nat.mul_le_mul (pay u.first q).2.2 (pay u.second q).2.2)

theorem without_small (a : Accurate u q) (sm : 2^h≤Nat.card (overlap q u))
    (small : u.first.L+u.second.L=0) :
    q*64+min q (2*h)≤u.total q := by
  let A := image q (paid u.first)
  let B := image q (paid u.second)
  let _ : Finite A := (pay u.first q).2.1
  let _ : Finite B := (pay u.second q).2.1
  let _ := finite_integers I q
  obtain ⟨_,x⟩ := (pay u.first q).1
  obtain ⟨_,y⟩ := (pay u.second q).1
  have sub := Fraction.covers_all u a small
  unfold overlap at sm
  have m := Nat.mul_le_mul_right (Nat.card (integers I q)) sm
  have l := m.trans ((Fraction.one_side _ _ _ sub).trans
    (Nat.mul_le_mul (pay u.first q).2.2 (Fraction.integer_count y q)))
  rw [sup_comm] at sub
  rw [inf_comm] at m
  have r := m.trans ((Fraction.one_side _ _ _ sub).trans
    (Nat.mul_le_mul (pay u.second q).2.2 (Fraction.integer_count x q)))
  rw [size,Fintype.card_fin,← pow_add,← pow_add] at l r
  have e := Fraction.exponents l
  have f := Fraction.exponents r
  have rk := Nat.add_le_add (part u.first q) (part u.second q)
  unfold Book.total
  by_cases large : 64+1≤(paid u.first).rank+(paid u.second).rank
  · have z := Nat.mul_le_mul_left q large
    rw [Nat.mul_succ,Nat.mul_add q (paid u.first).rank] at z
    omega
  · have z := Nat.mul_le_mul_left q (show (paid u.first).rank+(paid u.second).rank≤64 by omega)
    rw [Nat.mul_add q (paid u.first).rank] at z
    omega

theorem locked (hq : 7≤q) (a : Accurate u q) (sm : 2^h≤Nat.card (overlap q u))
    (constraint : Signal.tied u) :
    q*64+min q (2*h)≤u.total q := by
  rcases constraint with g|l
  · by_cases enough : q*64+q≤u.total q
    · exact (Nat.add_le_add le_rfl (min_le_left _ _)).trans enough
    have w := Window.uniform (u.first.L+u.second.L)
      (by positivity : (0:ℝ)<1/2^q) (Window.size 6 hq) a.2
    have full := Matrix.rank_of_det_ne_zero (abs_pos.mp w.1)
    have expr := Fraction.sum u
    rw [g,add_zero] at expr
    have e : 1-(u.first.L+u.second.L)=paid u.first+paid u.second :=
      sub_eq_iff_eq_add.mpr expr
    rw [e,Fintype.card_fin] at full
    have r := Determinant.rank_add_le (paid u.first) (paid u.second)
    rw [full] at r
    have lo := Nat.mul_le_mul_left q r
    rw [Nat.mul_add] at lo
    have p := Nat.add_le_add (Fraction.charge u.first q) (Fraction.charge u.second q)
    have small : u.total 0<q := by
      unfold Book.total at *
      change q*64≤_ at lo
      omega
    exact without_small a sm (Fraction.exact_sum u a small)
  · exact without_small a sm l

end
end VerifierLift.Duo
