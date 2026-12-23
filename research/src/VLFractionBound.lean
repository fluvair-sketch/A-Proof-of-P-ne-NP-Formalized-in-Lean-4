import VLFractionHeight

/-!
Between consecutive full-q-bit retention thresholds. With zero
aggregate small error the intermediate slope is two, capped by
one full rank. The second interval keeps the same bound under
the original, possibly nonzero aggregate tolerance.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay Residue
variable {E q b s : ℕ} {K : Type} [Fintype K] [DecidableEq K] {u : Book E}

def keeps (u : Book E) (q b s : ℕ) :=
  2^(q*(2^E-b)+s) ≤ Nat.card (shared q u)

def floor (E r q b s : ℕ) := q*(2^E-b+r)+min q (2*s)

theorem exponents {n m : ℕ} (h : (2:ℕ)^n≤2^m) : n≤m :=
  le_of_not_gt fun g => not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) g)

theorem lost (h : keeps u q b s) (r : ℕ) :
    2^(q*(2^E-b+r)+s) ≤ Nat.card (shared q u)*2^(q*r) := by
  have a := Nat.mul_le_mul_right (2^(q*r)) h
  rwa [← pow_add,add_right_comm,← Nat.mul_add] at a

theorem no_small (d : Clear 0 (DefectBill.change u.run))
    (square : DefectBill.change u.run*DefectBill.change u.run=0)
    (extract : Dual (DefectBill.change u.run) K)
    (a : Accurate u q) (z : u.first.L+u.second.L=0) (h : keeps u q b s) :
    floor E (Fintype.card K) q b s ≤ u.total q := by
  let base := 2^E-b+Fintype.card K
  by_cases enough : q*base+q≤u.total q
  · exact (Nat.add_le_add le_rfl (min_le_left _ _)).trans enough
  have front := Nat.add_le_add (part u.first q) (part u.second q)
  change _≤u.total q at front
  have both : q*(paid u.first).rank+q*(paid u.second).rank ≤ q*base := by
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    by_contra! more
    have p := Nat.mul_le_mul_left q more
    rw [Nat.mul_succ] at p
    rw [← Nat.mul_add] at front
    exact enough (p.trans front)
  obtain ⟨x,y⟩ := mixed (pay u.first q) (pay u.second q) d square extract (covers_all u a z)
  have p := exponents ((lost h (Fintype.card K)).trans x)
  have r := exponents ((lost h (Fintype.card K)).trans y)
  change q*base+min q (2*s)≤u.first.price q+u.second.price q
  unfold base at *
  omega

theorem rank_floor (d : Clear 0 (DefectBill.change u.run))
    (nil : DefectBill.change u.run*DefectBill.change u.run=0)
    (extract : Dual (DefectBill.change u.run) K)
    (size : 2≤2^E) (pos : 0<s) (h : keeps u q 2 s) :
    2^E-2+Fintype.card K≤(paid u.first).rank+(paid u.second).rank := by
  obtain ⟨a,b⟩ := minimum_rank (pay u.first q) (pay u.second q) d nil extract
  have l := exponents (Nat.le_trans h a)
  have r := exponents ((lost h (Fintype.card K)).trans b)
  rw [Fintype.card_fin] at r
  have x : 2^E-2<(paid u.first).rank := by
    by_contra! lo
    have e := Nat.mul_le_mul_left q lo
    omega
  have y : 2^E-2+Fintype.card K < 2^E+(paid u.second).rank := by
    by_contra! lo
    have e := Nat.mul_le_mul_left q lo
    omega
  omega

theorem second (d : Clear 0 (DefectBill.change u.run))
    (nil : DefectBill.change u.run*DefectBill.change u.run=0)
    (extract : Dual (DefectBill.change u.run) K)
    (size : 2≤2^E) (pos : 0<s) (a : Accurate u q) (h : keeps u q 2 s) :
    floor E (Fintype.card K) q 2 s ≤ u.total q := by
  by_cases lt : u.total 0<q
  · exact no_small d nil extract a (exact_sum u a lt) h
  have price := Nat.add_le_add (charge u.first q) (charge u.second q)
  have low := Nat.mul_le_mul_left q (rank_floor d nil extract size pos h)
  rw [Nat.mul_add q (paid u.first).rank] at low
  unfold floor Book.total at *
  omega

end
end VerifierLift.Fraction
