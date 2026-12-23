import OwnConeRateBill
import Mathlib.Data.Nat.Find

/-! Select an integer depth by a maximal affordable fifth power.
The next integer fails, which gives a lower bound at the same depth.
All bit lengths and gate budgets are natural numbers. -/
namespace CoastlineQ.Own.ConeRate
open Complexity

def loss (K : ℕ) := ((K+1).size+6)*(K+1)*3^5

theorem positive (K : ℕ) : 0<loss K := by unfold loss;positivity

private theorem cost_lower {n U H C : ℕ} (h : 1≤H) (low : n≤U)
    (next : U*((H+1).size+1)<C*(H+1+1)^5) :
    U*(n.size+1) ≤ ((C.size+6)*C*3^5)*H^5 := by
  have bigger : n<C*(H+1+1)^5 :=
    (low.trans (Nat.le_mul_of_pos_right U (Nat.succ_pos _))).trans_lt next
  have units : H+1+1 ≤ 2^((H+1).size) := Nat.lt_size_self _
  have ln : n.size ≤ C.size+(H+1).size*5 := by
    apply Nat.size_le.mpr
    rw [pow_add,pow_mul]
    exact bigger.trans_le (Nat.mul_le_mul (Nat.lt_size_self C).le (Nat.pow_le_pow_left units _))
  have logs : n.size+1 ≤ (C.size+6)*((H+1).size+1) := by nlinarith
  calc
    _ ≤ U*((C.size+6)*((H+1).size+1)) := Nat.mul_le_mul_left _ logs
    _ = (C.size+6)*(U*((H+1).size+1)) := by ring
    _ ≤ (C.size+6)*(C*(H+1+1)^5) := Nat.mul_le_mul_left _ next.le
    _ ≤ (C.size+6)*(C*(3*H)^5) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by ring

/-- Vary the available budget from linear to quadratic. In particular,
one may use U=n for a family of windows and U=n*sqrt(n) for one root. -/
theorem balanced (K n U : ℕ) (large : 32*(K+1)≤n) (low : n≤U) (high : U≤n^2) :
    ∃ H, 1≤H ∧ H<n ∧ K*(H+1)^5 ≤ U*(H.size+1) ∧
      U*(n.size+1) ≤ loss K*H^5 := by
  let C := K+1
  let ok (h : ℕ) := C*(h+1)^5 ≤ U*(h.size+1)
  have one : ok 1 := by
    change C*32 ≤ U*((1:ℕ).size+1)
    exact (show C*32≤U by unfold C;omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have no : ¬ok n := by
    intro paid
    have left := (Nat.le_mul_of_pos_left ((n+1)^5) (Nat.succ_pos K)).trans paid
    have right : U*(n.size+1) ≤ n^2*(n+1) := Nat.mul_le_mul high (Nat.succ_le_succ (size_small n))
    have lt : n^2 < (n+1)^4 := (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide : 2≠0)).trans_le
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
    have strict : n^2*(n+1) < (n+1)^5 := by
      rw [pow_succ (n+1) 4]
      exact Nat.mul_lt_mul_of_pos_right lt (Nat.succ_pos _)
    exact (not_lt_of_ge (left.trans right)) strict
  let H := Nat.findGreatest ok n
  have pos : 1≤H := Nat.le_findGreatest (by omega : 1≤n) one
  have paid : ok H := Nat.findGreatest_spec (by omega : 1≤n) one
  have short : H<n := lt_of_le_of_ne (Nat.findGreatest_le n) (fun e => no (e ▸ paid))
  have edge : ¬ok (H+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self H) short
  refine ⟨H,pos,short,(Nat.mul_le_mul_right _ (Nat.le_succ K)).trans paid,?_⟩
  exact cost_lower (C:=C) pos low (lt_of_not_ge edge)

theorem scale (K : ℕ) :
    ∃ L N, 0<L ∧ ∀ n≥N, ∃ H, 1≤H ∧ H<n ∧
      K*(H+1)^5 ≤ Size.width n*(H.size+1) ∧ Size.width n*(n.size+1) ≤ L*H^5 := by
  refine ⟨loss K,32*(K+1),positive K,?_⟩
  intro n large
  apply balanced _ _ _ large
  · exact Nat.le_mul_of_pos_right _ (Nat.le_sqrt.mpr (by omega))
  · rw [Size.width,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)

private theorem affordable {B w H mult U : ℕ} {D : TMDesc}
    (start : 2*(mult*factor B D)*(w+1) ≤ U)
    (price : 2*(mult*factor B D)*(H+1)^5 ≤ U*(H.size+1)) :
    mult*fee B D w (2*H) ≤ U := by
  have shared := Nat.mul_le_mul_left mult (rate B D w H (2*H) le_rfl)
  rw [←Nat.mul_assoc,←Nat.mul_assoc mult (factor B D)] at shared
  have first := Nat.mul_le_mul_right (H.size+1) start
  rw [Nat.mul_assoc (2*(mult*factor B D)),Nat.mul_assoc 2] at first
  rw [Nat.mul_assoc 2] at price
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<H.size+1)
  apply shared.trans
  rw [Nat.mul_add]
  omega

private theorem halves (C : ℕ) :
    ∃ L N, 0<L ∧ ∀ n≥N, ∃ H, 1≤H ∧ H<n ∧
      2*C*(2*n+3+1) ≤ Size.width n ∧
      2*C*(H+1)^5 ≤ Size.width n*(H.size+1) ∧
      Size.width n*(n.size+1) ≤ L*H^5 := by
  obtain ⟨L,N,pos,h⟩ := scale (2*C)
  refine ⟨L,max N ((12*C)^2),pos,?_⟩
  intro n hn
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  obtain ⟨H,one,lt,price,depth⟩ := h n a
  refine ⟨H,one,lt,?_,price,depth⟩
  have ample : 12*C≤Nat.sqrt n := Nat.le_sqrt.mpr (by rw [←pow_two];exact b)
  calc
    2*C*(2*n+3+1) ≤ 2*C*(6*n) := Nat.mul_le_mul_left _ (by omega)
    _ = n*(12*C) := by ring
    _ ≤ Size.width n := Nat.mul_le_mul_left _ ample

/-- The actual doubled-radius gate count fits any fixed fraction of
the integer n*sqrt(n) budget at a depth with the logarithmic gain. -/
theorem fits (B : ℕ) (D : TMDesc) (mult : ℕ) :
    ∃ L N, 0<L ∧ ∀ n≥N, ∃ H, 1≤H ∧ H<n ∧
      mult*fee B D (2*n+3) (2*H) ≤ Size.width n ∧
      Size.width n*(n.size+1) ≤ L*H^5 := by
  obtain ⟨L,N,pos,h⟩ := halves (mult*factor B D)
  refine ⟨L,N,pos,?_⟩
  intro n big
  obtain ⟨H,one,lt,start,price,depth⟩ := h n big
  exact ⟨H,one,lt,affordable (B:=B) (D:=D) (H:=H) (mult:=mult)
    (w:=2*n+3) (U:=Size.width n) start price,depth⟩

end CoastlineQ.Own.ConeRate
#print axioms CoastlineQ.Own.ConeRate.balanced
#print axioms CoastlineQ.Own.ConeRate.scale
#print axioms CoastlineQ.Own.ConeRate.fits
