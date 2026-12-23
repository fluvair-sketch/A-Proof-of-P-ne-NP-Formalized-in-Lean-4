import OwnRunBound

/-! Eliminate the additive input cost and the source time from
inside the binary length. All inequalities use natural numbers. -/
namespace CoastlineQ.Own.ScaleBound
open Complexity
open scoped Classical
noncomputable section
variable {n t K : ℕ}

theorem growth (s : ℕ) (l : 16≤s) : s^3≤2^(s-1) := by
  induction s,l using Nat.le_induction with
  | base => decide
  | succ s h ih =>
    have a : (s+1)^3≤s^3*2 := by
      have x := Nat.mul_le_mul_right (s^2) h
      have y := Nat.mul_le_mul_right s h
      nlinarith
    rw [show s+1-1=(s-1)+1 by omega,pow_succ]
    exact a.trans (Nat.mul_le_mul_right _ ih)

def threshold (K : ℕ) := 2^(max 16 (4*(9*K)^2))
def constant (K : ℕ) := 9*K+2

theorem absorb (big : threshold K≤n) : 9*K*(n.size+1)≤Nat.sqrt n := by
  have l : max 16 (4*(9*K)^2)<n.size := Nat.lt_size.mpr big
  apply Nat.le_sqrt'.mpr
  rw [mul_pow]
  calc
    _ ≤ (9*K)^2*(2*n.size)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (4*(9*K)^2)*n.size^2 := by ring
    _ ≤ n.size*n.size^2 := Nat.mul_le_mul_right _ (by omega)
    _ = n.size^3 := by ring
    _ ≤ 2^(n.size-1) := growth _ (by omega)
    _ ≤ n := Nat.lt_size.mp (by omega)

theorem small_log (tame : t≤n^2) :
    (n+t+1).size+1≤3*(n.size+1) := by
  have h : n+t+1≤(n+1)*(n+1) := by nlinarith
  have u : (n+1).size≤n.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self n
    omega
  have v := (Nat.size_le_size h).trans (Charge.size_mul _ _)
  omega

theorem positive (big : threshold K≤n) : 0<n := (Nat.two_pow_pos _).trans_le big

theorem slow (big : threshold K≤n) (tame : t≤n^2)
    (lower : Size.width n<K*Charge.work (n+t+1)) :
    Size.width n<constant K*t*(n.size+1) := by
  have pos := positive big
  have log := small_log tame
  unfold Charge.work at lower
  have a : n<t := by
    by_contra! l
    apply Nat.not_le_of_lt lower
    calc
      _ ≤ K*((3*n)*(3*(n.size+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) log)
      _ = n*(9*K*(n.size+1)) := by ring
      _ ≤ n*Nat.sqrt n := Nat.mul_le_mul_left _ (absorb big)
  apply lower.trans_le
  calc
    _ ≤ K*((3*t)*(3*(n.size+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) log)
    _ = (9*K)*t*(n.size+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

theorem long (K : ℕ) (h : n^2<t) :
    Size.width n<constant K*t*(n.size+1) := by
  have l : Size.width n≤n^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left n (Nat.sqrt_le_self n)
  have a : t≤constant K*t := Nat.le_mul_of_pos_left _ (by unfold constant;omega)
  exact (l.trans_lt h).trans_le (a.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem unbounded (big : threshold K≤n)
    (lower : t≤n^2 → Size.width n<K*Charge.work (n+t+1)) :
    Size.width n<constant K*t*(n.size+1) := by
  rcases le_or_gt t (n^2) with l|l
  · exact slow big l (lower l)
  exact long _ l

end
end CoastlineQ.Own.ScaleBound
#print axioms CoastlineQ.Own.ScaleBound.absorb
#print axioms CoastlineQ.Own.ScaleBound.unbounded
