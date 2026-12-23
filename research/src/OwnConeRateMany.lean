import OwnConeRate

/-! One integer depth works for every number of windows in a fixed
fraction of sqrt(n). Startup costs are included in every window. -/
namespace CoastlineQ.Own.ConeRate
open Complexity

def line (B : ℕ) (D : TMDesc) := 7*factor B D

private theorem per_window {n H U K : ℕ} (pos : 0<n)
    (scale : 1*(H+1)^5 ≤ n*(H.size+1))
    (price : U*(H.size+1) ≤ K*((2*n+3+1)*(H.size+1)+(H+1)^5)) :
    U ≤ 7*K*n := by
  rw [Nat.one_mul] at scale
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<H.size+1)
  apply price.trans
  calc
    _ ≤ K*(6*n*(H.size+1)+n*(H.size+1)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) scale)
    _ = _ := by ring

theorem linear (B : ℕ) (D : TMDesc) (n : ℕ) (large : 64≤n) :
    ∃ H, 1≤H ∧ H<n ∧ fee B D (2*n+3) (2*H) ≤ line B D*n ∧
      n*(n.size+1) ≤ loss 1*H^5 := by
  obtain ⟨H,pos,small,limit,depth⟩ := balanced 1 n n large le_rfl (Nat.le_self_pow (by decide) n)
  exact ⟨H,pos,small,per_window (by omega) limit (rate B D (2*n+3) H (2*H) le_rfl),depth⟩

theorem many (B : ℕ) (D : TMDesc) (mult n : ℕ) (large : 64≤n) :
    ∃ H, 1≤H ∧ H<n ∧ n*(n.size+1) ≤ loss 1*H^5 ∧
      ∀ m : ℕ, mult*line B D*m ≤ Nat.sqrt n →
        mult*m*fee B D (2*n+3) (2*H) ≤ Size.width n := by
  obtain ⟨H,pos,small,price,depth⟩ := linear B D n large
  refine ⟨H,pos,small,depth,?_⟩
  intro m cap
  apply (Nat.mul_le_mul_left (mult*m) price).trans
  rw [show mult*m*(line B D*n)=n*(mult*line B D*m) by ring]
  exact Nat.mul_le_mul_left _ cap

end CoastlineQ.Own.ConeRate
#print axioms CoastlineQ.Own.ConeRate.linear
#print axioms CoastlineQ.Own.ConeRate.many
