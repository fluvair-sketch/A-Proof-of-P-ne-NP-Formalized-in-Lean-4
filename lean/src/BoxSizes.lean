import BoxAgree

/-! Advice and errors share a counting budget. In blocks of 16
outputs we allow one advice bit and tolerate two wrong predictions.
The estimates below use integer powers throughout. -/
namespace KnotRoundTrip.Next.BoxParity
open Complexity Complexity.Smolensky Finset
open scoped Classical
noncomputable section
variable {r n H D : ℕ}

variable {m t : ℕ}

theorem expand_all (m : ℕ) :
    (∑ s : Finset (Fin m), 8^(m-s.card))=(9:ℕ)^m := by
  have l := Finset.prod_add (fun _ => (1:ℕ)) (fun _ => (8:ℕ)) (univ : Finset (Fin m))
  rw [show (univ : Finset (Fin m)).powerset=univ from by ext;simp] at l
  simp only [Finset.prod_const,card_univ,Fintype.card_fin,one_pow,one_mul,
    card_sdiff_of_subset (subset_univ _)] at l
  exact l.symm

theorem ball (t : ℕ) :
    (small (16*t) (2*t)).card≤2^(9*t) := by
  let s := small (16*t) (2*t)
  have e : s.card*8^(14*t)≤9^(16*t) := by
    calc
      _ = ∑ _u∈s, 8^(14*t) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ u∈s, 8^(16*t-u.card) := by
        apply sum_le_sum
        intro u h
        apply Nat.pow_le_pow_right (by decide)
        have b : u.card≤2*t := (mem_filter.mp h).2
        omega
      _ ≤ ∑ u : Finset (Fin (16*t)), 8^(16*t-u.card) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := expand_all _
  have c : 9^16≤(2:ℕ)^9*8^14 := by decide
  have r := Nat.pow_le_pow_left c t
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at r
  exact Nat.le_of_mul_le_mul_right (e.trans r) (by positivity)

theorem budget {s b : ℕ} {t : ℕ} (l : 10*s≤6*b) :
    3^t*(2^(10*t)*s^(16*t))≤b^(16*t) := by
  have p : 5*s≤3*b := by omega
  have compare : 3*(2^10*s^16)≤b^16 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(5:ℕ)^16 from by decide)
    calc
      _ = 3*2^10*(5*s)^16 := by ring
      _ ≤ 3*2^10*(3*b)^16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p _)
      _ = (3*2^10*3^16)*b^16 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have z := Nat.pow_le_pow_left compare t
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul] at z
  exact z

theorem adequate {r n t D : ℕ} (a : r=16*t)
    (v : 100*(r*D+1)^2≤n+1) :
    3^t*(2^t*(small r (2*t)).card * (small n (n/2+r*D)).card^r) ≤ 2^(r*n) := by
  subst r
  have p : 2^t*(small (16*t) (2*t)).card≤2^(10*t) := by
    rw [show 10*t=t+9*t by omega,pow_add]
    exact Nat.mul_le_mul_left _ (ball t)
  have b := budget (t:=t) (Smolensky.ten_mul_card_le n (16*t*D) v)
  rw [←pow_mul,mul_comm n] at b
  exact (Nat.mul_le_mul_left (3^t) (Nat.mul_le_mul_right _ p)).trans b

end
end KnotRoundTrip.Next.BoxParity
