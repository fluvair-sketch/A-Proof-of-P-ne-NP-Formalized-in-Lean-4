import OwnCubeMargin

/-! The circuit appended to enforce the input-head rule takes a
vanishing fraction of the original byte cap. This is an additive
charge on the actual serialization, not a new allowed witness size. -/
namespace CoastlineQ.Own.Cube.Pinned
open Complexity
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

variable {j n : ℕ} (A : TM j)

private theorem root (b : ℕ) (large : 2*b^2≤n) : b*Nat.sqrt (2*n^3)≤n^2 := by
  suffices (b*Nat.sqrt (2*n^3))*(b*Nat.sqrt (2*n^3))≤n^2*n^2 from
    le_of_not_gt (fun h => this.not_gt (Nat.mul_self_lt_mul_self h))
  calc
    _ = b^2*(Nat.sqrt (2*n^3))^2 := by ring
    _ ≤ b^2*(2*n^3) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = 2*b^2*n^3 := by ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ large
    _ = n^2*n^2 := by ring

private theorem charge_bound (k q : ℕ) (big : 1≤n) (linear : 2*(q*(6*k+1))*(100+12*k)≤n)
    (radical : 2*(4*(q*(6*k+1)))^2≤n) :
    q*Charge.extra (width (2*n+3)) (Nat.sqrt (2*n^3)) (k*(2*n+3+1)) ≤ n^3 := by
  let a := q*(6*k+1)
  let b := 100+12*k
  let g := Nat.sqrt (2*n^3)
  have size := Nat.mul_le_mul_left k (show 2*n+3+1≤6*n by omega)
  rw [show k*(6*n)=6*k*n by ring] at size
  have outer : k*(2*n+3+1)+1≤(6*k+1)*n := by rw [Nat.add_mul];omega
  have inner : 2*(width (2*n+3)+g+k*(2*n+3+1)+1)+8≤b*n+2*g := by
    unfold width b
    rw [Nat.add_mul,show 12*k*n=2*(6*k*n) by ring]
    omega
  have bpart : 2*(a*(b*n))≤n^2 := by
    rw [show 2*(a*(b*n))=2*a*b*n by ring,pow_two]
    exact Nat.mul_le_mul_right _ linear
  have gpart : 2*(a*(2*g))≤n^2 := by
    rw [show 2*(a*(2*g))=4*a*g by ring]
    exact root _ radical
  have add : a*(b*n+2*g)≤n^2 := by rw [Nat.mul_add];omega
  unfold Charge.extra
  calc
    _ ≤ q*(((6*k+1)*n)*(b*n+2*g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul outer inner)
    _ = n*(a*(b*n+2*g)) := by unfold a;ring
    _ ≤ n*n^2 := Nat.mul_le_mul_left _ add
    _ = n^3 := by ring

theorem vanishes (q : ℕ) : ∃ N, ∀ n≥N, q*fee A n≤n^3 := by
  let a := q*(6*copies A+1)
  let b := 100+12*copies A
  refine ⟨max 1 (max (2*a*b) (2*(4*a)^2)),fun n h => ?_⟩
  obtain ⟨x,y⟩ := max_le_iff.mp h
  obtain ⟨u,v⟩ := max_le_iff.mp y
  exact charge_bound _ _ x u v

theorem slack (q : ℕ) (pos : 0<q) :
    ∃ N, ∀ n≥N, ∀ c : ℕ, q*c≤(q-1)*n^3 → c+fee A n≤n^3 := by
  obtain ⟨N,enough⟩ := vanishes A q
  refine ⟨N,fun n h c room => ?_⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  apply (Nat.add_le_add room (enough n h)).trans
  rw [←Nat.succ_mul,show (q-1).succ=q by omega]

end
end CoastlineQ.Own.Cube.Pinned
#print axioms CoastlineQ.Own.Cube.Pinned.vanishes
#print axioms CoastlineQ.Own.Cube.Pinned.slack
