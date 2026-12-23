import OwnCubeBandSplit

/-! With one endpoint available, at most one child needs a recursive
    estimate. Once the two endpoints are both available the square bound
    suffices. Without an endpoint the first occupied split gives two
    one-sided subproblems. -/
namespace CoastlineQ.Own.Cube.Band
open scoped Classical
noncomputable section
variable {n N : ℕ} {P : Bits → Prop}

private def cost : ℕ → ℕ
  | 0 => 1
  | n+1 => cost n + 2^((n+1)/2)

private theorem cost_step (i : ℕ) : cost (i+1) = cost i + 2^((i+1)/2) := rfl

private theorem half {u : ℕ} (h : u^2≤2^n) : u≤2^((n+1)/2) := by
  by_contra! over
  have big : (2^((n+1)/2))^2 < u^2 := Nat.pow_lt_pow_left over (by decide)
  rw [←pow_mul] at big
  exact big.not_ge (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem base (P : Bits → Prop) (s : Bits) : (group P 0 s).card≤1 := by
  simpa only [Fintype.card_fun,Fintype.card_fin,pow_zero] using Finset.card_le_univ (group P 0 s)

private theorem anchored (h : Small P N) (n : ℕ) (s : Bits) (len : n+s.length=N)
    (side : Lower P n s ∨ Upper P n s) : (group P n s).card≤cost n := by
  induction n generalizing s with
  | zero => exact base P s
  | succ n ih =>
    have size (b : Bool) : n+(b::s).length=N := by rw [List.length_cons];omega
    have child (b : Bool) := ih (b::s) (size b)
      (side.imp (fun a => a.child b) (fun a => a.child b))
    rw [split_count,cost]
    rcases side with low|high
    · by_cases right : 0<(group P n (true::s)).card
      · have cap := half (h n _ (size false) (low.child false) (from_right right))
        exact (Nat.add_le_add cap (child true)).trans_eq (Nat.add_comm _ _)
      exact Nat.add_le_add (child false) ((Nat.le_of_not_gt right).trans (Nat.zero_le _))
    · by_cases left : 0<(group P n (false::s)).card
      · have cap := half (h n _ (size true) (from_left left) (high.child true))
        exact Nat.add_le_add (child false) cap
      rw [Nat.add_comm (cost n)]
      exact Nat.add_le_add ((Nat.le_of_not_gt left).trans (Nat.zero_le _)) (child true)

private theorem total (h : Small P N) (n : ℕ) (s : Bits) (len : n+s.length=N) :
    (group P n s).card≤2*cost (n-1) := by
  induction n generalizing s with
  | zero => exact (base P s).trans (by decide)
  | succ n ih =>
    have size (b : Bool) : n+(b::s).length=N := by rw [List.length_cons];omega
    have mono : cost (n-1) ≤ cost n := by
      cases n with
      | zero => exact le_rfl
      | succ u => rw [Nat.add_sub_cancel,cost_step];exact Nat.le_add_right _ _
    rw [split_count,Nat.add_sub_cancel]
    by_cases left : 0<(group P n (false::s)).card
    · by_cases right : 0<(group P n (true::s)).card
      · have a := anchored h n _ (size false) (.inr (from_right right))
        have b := anchored h n _ (size true) (.inl (from_left left))
        omega
      have := ih (false::s) (size false)
      omega
    have := ih (true::s) (size true)
    omega

private theorem even_cost (m : ℕ) : cost (2*m) ≤ 3*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ,cost_step (2*m+1),cost_step (2*m),
      show (2*m+1+1)/2=m+1 by omega,show (2*m+1)/2=m by omega,pow_succ]
    omega

private theorem odd_cost (m : ℕ) : cost (2*m+1) ≤ 4*2^m := by
  rw [cost,show (2*m+1)/2=m by omega]
  have := even_cost m
  omega

theorem bound (P : Bits → Prop) (m : ℕ) (h : Small P (2*m)) :
    (group P (2*m) []).card ≤ 4*2^m := by
  have cap := total h (2*m) [] rfl
  cases m with
  | zero => exact cap.trans (by decide)
  | succ m =>
    rw [show 2*(m+1)-1=2*m+1 by omega] at cap
    rw [pow_succ]
    have := odd_cost m
    omega

end
end CoastlineQ.Own.Cube.Band
#print axioms CoastlineQ.Own.Cube.Band.bound
