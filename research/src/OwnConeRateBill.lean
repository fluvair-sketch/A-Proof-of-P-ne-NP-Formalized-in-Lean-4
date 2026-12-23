import OwnBox

/-! Charge the actual integer quotient in the local table price.
The clock and address length can be clipped to the original width
without requiring that either H or twice H fit the field. -/
namespace CoastlineQ.Own.ConeRate
open Complexity

def table (B : ℕ) (D : TMDesc) := 128*(1 + 2^(D.w+7)*(2*(B+4))^5)
def factor (B : ℕ) (D : TMDesc) := 143 + table B D
def fee (B : ℕ) (D : TMDesc) (w R : ℕ) :=
  let a := Keys.arity D (Box.low w B R)
  140*(w+1)+128*2^a/(a+1)+3

private theorem sizePower (n : ℕ) : 2^n.size ≤ 2*(n+1) := by
  by_cases z : n.size=0
  · rw [z,pow_zero];omega
  have lower : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  rw [show n.size=n.size-1+1 by omega,pow_succ]
  omega

theorem size_small (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem key_space (B : ℕ) (D : TMDesc) (w H R : ℕ) (r : R≤2*H) :
    2^(Keys.arity D (Box.low w B R)) ≤
      (2^(D.w+7)*(2*(B+4))^5)*(H+1)^5 := by
  have power := (Nat.pow_le_pow_right (by decide : 0<2)
    (show Box.low w B R ≤ (B+2*R+1).size from min_le_right ..)).trans (sizePower _)
  have tight : 2^(Box.low w B R) ≤ 2*(B+4)*(H+1) :=
    power.trans (by nlinarith)
  rw [Keys.arity,Nat.add_assoc, Nat.add_comm (5*Box.low w B R),
    pow_add,Nat.mul_comm 5 (Box.low w B R),pow_mul,Nat.mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tight _)

theorem lookup (B : ℕ) (D : TMDesc) (w H R : ℕ) (r : R≤2*H) :
    let a := Keys.arity D (Box.low w B R)
    128*2^a/(a+1)*(H.size+1) ≤ table B D*(H+1)^5 := by
  intro a
  let K := 2^(D.w+7)*(2*(B+4))^5
  change _ ≤ 128*(1+K)*(H+1)^5
  by_cases small : H.size ≤ a
  · have v : 2^a ≤ K*(H+1)^5 := key_space B D w H R r
    calc
      _ ≤ 128*2^a/(a+1)*(a+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ small)
      _ ≤ 128*2^a := Nat.div_mul_le_self _ _
      _ ≤ 128*(K*(H+1)^5) := Nat.mul_le_mul_left _ v
      _ ≤ _ := by
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · have few : 2^a ≤ H := Nat.lt_size.mp (lt_of_not_ge small)
    have q : 128*2^a/(a+1) ≤ 128*(H+1) :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
    have h := Nat.mul_le_mul q (Nat.succ_le_succ (size_small H))
    apply h.trans
    rw [Nat.mul_assoc 128 (H+1),←pow_two]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.pow_le_pow_right (Nat.succ_pos H) (by decide))

theorem rate (B : ℕ) (D : TMDesc) (w H R : ℕ) (r : R≤2*H) :
    fee B D w R * (H.size+1) ≤ factor B D * ((w+1)*(H.size+1)+(H+1)^5) := by
  let a := Keys.arity D (Box.low w B R)
  have rom : 128*2^a/(a+1)*(H.size+1) ≤ table B D*(H+1)^5 := lookup B D w H R r
  have small : 140*(w+1)+3 ≤ 143*(w+1) := by omega
  calc
    _ = (140*(w+1)+3)*(H.size+1) + 128*2^a/(a+1)*(H.size+1) := by
      change (140*(w+1)+128*2^a/(a+1)+3)*(H.size+1) = _
      rw [Nat.add_right_comm,Nat.add_mul]
    _ ≤ 143*(w+1)*(H.size+1)+table B D*(H+1)^5 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ small) rom
    _ ≤ _ := by
      rw [Nat.mul_assoc 143,Nat.mul_add (factor B D)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem single (B : ℕ) (D : TMDesc) :
    ∃ K, ∀ w H : ℕ, H≤2^w →
      (140*(w+1)+128*2^(Keys.arity D (Box.low w B H))/(Keys.arity D (Box.low w B H)+1)+3)*
        (H.size+1) ≤ K*((w+1)*(H.size+1)+(H+1)^5) :=
  ⟨factor B D,fun w H _ => rate B D w H H (by omega)⟩

theorem double (B : ℕ) (D : TMDesc) :
    ∃ K, ∀ w H : ℕ, H≤2^w →
      (140*(w+1)+128*2^(Keys.arity D (Box.low w B (2*H)))/(Keys.arity D (Box.low w B (2*H))+1)+3)*
        (H.size+1) ≤ K*((w+1)*(H.size+1)+(H+1)^5) :=
  ⟨factor B D,fun w H _ => rate B D w H (2*H) le_rfl⟩

end CoastlineQ.Own.ConeRate
#print axioms CoastlineQ.Own.ConeRate.rate
#print axioms CoastlineQ.Own.ConeRate.single
#print axioms CoastlineQ.Own.ConeRate.double
