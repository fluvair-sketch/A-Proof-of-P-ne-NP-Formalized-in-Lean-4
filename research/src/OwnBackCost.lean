import OwnPatchProof
import OwnConeRateBill
import OwnCostFloor

/-! Convert the charged local tables to the original code price,
then express the total in terms of the cone radius and the cost
allowed per independent older observation. -/
namespace CoastlineQ.Own.AllBack
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Contest Backward
open scoped Classical
noncomputable section

variable {P : Packet} {n m w b h k L d : ℕ} {C : RawCircuit}

theorem raw (clk : w=2*n+3) (v : C.WellFormed (width w)) :
    C.encode.length≤2*(30*(C.length+n+1))^2 := by
  have bound : width w+C.length+2≤30*(C.length+n+1) := by unfold width;omega
  apply (RawCircuit.encode_length_le _ _ _ rfl v.2).trans
  exact le_trans (by nlinarith) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left bound 2))

theorem charge (clk : w=2*n+3) (v : C.WellFormed (width w)) :
    penalty n C.encode.length≤(8192*(C.length+n+1))^2 := by
  have a := raw clk v
  have b := Nat.pow_le_pow_left (show n+1≤C.length+n+1 by omega) 2
  unfold penalty
  nlinarith

theorem charged (clk : w=2*n+3) (v : C.WellFormed (width w)) :
    32*tally C≤2048*(C.length+n+1) := by
  have a := raw clk v
  have b := Nat.sqrt_le' (2*C.encode.length)
  have l : Nat.sqrt (2*C.encode.length)≤60*(C.length+n+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    nlinarith
  unfold tally
  omega

theorem crude (B : ℕ) (D : TMDesc) (w h : ℕ) :
    Box.cost D w B h ≤ ConeRate.factor B D*((w+1)+(h+1)^5) := by
  let a := Keys.arity D (Box.low w B h)
  have price := ConeRate.lookup B D w h h (by omega)
  have f : 128*2^a/(a+1)≤ConeRate.table B D*(h+1)^5 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos h.size)).trans price
  change 140*(w+1)+128*2^a/(a+1)+3≤_
  rw [Nat.mul_add (ConeRate.factor _ _)]
  apply le_trans _ (Nat.add_le_add
    (Nat.mul_le_mul_right (w+1) (show 143≤ConeRate.factor B D from Nat.le_add_right ..))
    (Nat.mul_le_mul_right ((h+1)^5) (show ConeRate.table B D≤ConeRate.factor B D from Nat.le_add_left ..)))
  omega

def rate (k L d : ℕ) := 8192*(4*k+L+4*d+1)
def total (n h b : ℕ) := n+1+(h+1)^5*(b+1)

theorem price (start : m≤k*(w+1)) (clk : w=2*n+3)
    {v u : ℕ} (old : v≤L*(h+1)^5)
    (localBill : u≤d*((w+1)+(h+1)^5)) :
    8192*(m+v*b+u+n+1)≤rate k L d*total n h b := by
  let R := total n h b
  have bulk : (h+1)^5≤R := by
    unfold R total
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)).trans (Nat.le_add_left ..)
  have growth : (h+1)^5*b≤R := by unfold R total;rw [Nat.mul_add];omega
  have big : n+1+(h+1)^5≤R := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  have prior : v*b≤L*R := (Nat.mul_le_mul_right b old).trans
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ growth)
  have small : m≤4*k*R := by
    rw [Nat.mul_comm 4 k,Nat.mul_assoc]
    exact start.trans (Nat.mul_le_mul_left _ (by omega))
  have patch : u≤4*d*R := by
    rw [Nat.mul_comm 4 d,Nat.mul_assoc]
    exact localBill.trans (Nat.mul_le_mul_left _ (by omega))
  unfold rate
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  change _≤(4*k+L+4*d+1)*R
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

variable {j : ℕ} (A : TM j) (x : Qualified A)

theorem pinned (norm : Reset.marked A) :
    ∃ k N, ∀ x : Qualified A, N≤length A x →
      ∃ D, candidate (packet A x) D ∧ Cone.pinned A x D ∧
        D.length≤k*((packet A x).w+1) := by
  obtain ⟨u,n,h⟩ := Park.paid A norm
  refine ⟨u,n,fun x l => ?_⟩
  obtain ⟨G,⟨v,invar,r⟩,c⟩ := h x l
  exact ⟨G,⟨v,invar⟩,fun t m a y p e => (r t m a y p e).1.1,c⟩

end
end CoastlineQ.Own.AllBack
#print axioms CoastlineQ.Own.AllBack.charge
#print axioms CoastlineQ.Own.AllBack.crude
#print axioms CoastlineQ.Own.AllBack.price
#print axioms CoastlineQ.Own.AllBack.pinned
