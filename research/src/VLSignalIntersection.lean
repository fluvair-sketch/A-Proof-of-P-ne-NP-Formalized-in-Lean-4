import VLRawExample

/-!
A common nonzero residue in the two paid output groups already
forces a whole unit of charge above qN, even with the allowed nonzero
small error. With zero total small error and q ≥ 2 it forces two.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Residue
variable {V : Type} [AddCommGroup V] {q n E : ℕ}

theorem half (B : Submodule ℤ V) {x : V}
    (period : (2^q:ℕ) • x=0) (hit : n • x∈B) (pos : 0<n) (lt : n<2^q) :
    (2^(q-1):ℕ) • x∈B := by
  let f := B.mkQ
  have a : addOrderOf (f x) ∣ 2^q := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,period,map_zero]
  have b : addOrderOf (f x) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero B).mpr hit
  obtain ⟨s,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp a
  have small : s<q := by
    have c := (Nat.le_of_dvd pos b).trans_lt lt
    rw [eq] at c
    exact lt_of_not_ge (fun l => not_lt_of_ge (Nat.pow_le_pow_right (by decide) l) c)
  have h : addOrderOf (f x) ∣ 2^(q-1) := by rw [eq];exact pow_dvd_pow _ (by omega)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul] at h
  exact (Submodule.Quotient.mk_eq_zero B).mp h

def Common (q : ℕ) (u : Book E) :=
  ∃ y, y≠0 ∧ y∈image q (paid u.first) ∧ y∈image q (paid u.second)

theorem twice {u : Book E} (common : Common q u) :
    2≤Nat.card ↥(image q (paid u.first) ⊓ image q (paid u.second)) := by
  let A := image q (paid u.first)
  let B := image q (paid u.second)
  let _ : Finite A := (pay u.first q).2.1
  let _ : Finite ↥(A⊓B) := finite_of inf_le_left
  obtain ⟨y,n,a,b⟩ := common
  have h : Nontrivial ↥(A⊓B) :=
    ⟨⟨⟨y,a,b⟩,0,fun e => n (congrArg Subtype.val e)⟩⟩
  let _ := Fintype.ofFinite ↥(A⊓B)
  change 1<Nat.card ↥(A⊓B)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff_nontrivial.mpr h

theorem sensitive {u : Book E} (hq : E+1≤q) (a : Accurate u q) (h : Common q u) :
    q*2^E+1≤u.total q := by
  let L := u.first.L+u.second.L
  have w := Window.uniform L (by positivity : (0:ℝ)<1/2^q) (Window.size E hq) a.2
  have le := covers (pay u.first q) (pay u.second q) a.1 (Fraction.sum u) w.1 w.2
  rw [size,Fintype.card_fin] at le
  have total := Nat.mul_le_mul (twice h) le
  rw [sums,← pow_succ'] at total
  apply Fraction.exponents
  rw [Book.total,pow_add 2 (u.first.price q) (u.second.price q)]
  exact total.trans (Nat.mul_le_mul (pay u.first q).2.2 (pay u.second q).2.2)

theorem sensitive_zero {u : Book E} (hq : 2≤q) (a : Accurate u q) (h : Common q u)
    (small : u.first.L+u.second.L=0) : q*2^E+2 ≤ u.total q := by
  let A := image q (paid u.first)
  let B := image q (paid u.second)
  let _ : Finite A := (pay u.first q).2.1
  let _ : Finite B := (pay u.second q).2.1
  let _ := finite_integers (Slot E) q
  obtain ⟨_,x⟩ := (pay u.first q).1
  obtain ⟨_,y⟩ := (pay u.second q).1
  have sub := Fraction.covers_all u a small
  have c := Nat.mul_le_mul_right (Nat.card (integers (Slot E) q)) (twice h)
  have l := c.trans ((Fraction.one_side _ _ _ sub).trans
    (Nat.mul_le_mul (pay u.first q).2.2 (Fraction.integer_count y q)))
  rw [sup_comm] at sub
  rw [inf_comm] at c
  have r := c.trans ((Fraction.one_side _ _ _ sub).trans
    (Nat.mul_le_mul (pay u.second q).2.2 (Fraction.integer_count x q)))
  rw [size,Fintype.card_fin,← pow_succ',← pow_add] at l r
  have e := Fraction.exponents l
  have f := Fraction.exponents r
  have rk := Nat.add_le_add (part u.first q) (part u.second q)
  by_cases big : 2^E+1≤(paid u.first).rank+(paid u.second).rank
  · have z := Nat.mul_le_mul_left q big
    rw [Nat.mul_succ,Nat.mul_add q (paid u.first).rank] at z
    unfold Book.total
    omega
  · have z := Nat.mul_le_mul_left q (show (paid u.first).rank+(paid u.second).rank≤2^E by omega)
    rw [Nat.mul_add q (paid u.first).rank] at z
    unfold Book.total
    omega

end
end VerifierLift.Signal
