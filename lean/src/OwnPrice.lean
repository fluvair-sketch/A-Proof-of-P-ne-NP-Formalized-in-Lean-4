import OwnCompile

/-! A single assembly with one expensive input, independent of the
number of states or possible terminal transitions. The constant on
the old *encoded bit length* is absolute. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native
open Quant
open scoped Classical
noncomputable section

def ample (M k : ℕ) := max 27 (8*M*(3*k+220)^2)

theorem allowance {M k n w : ℕ} (clock : w=2*n+3) (large : ample M k≤n) :
    8*M*(width w+k*(w+1)+64*(w+1)+7)^2 ≤ n^3 := by
  obtain ⟨pos,h⟩ := max_le_iff.mp large
  have small : k*(w+1)≤k*(3*n) := Nat.mul_le_mul_left _ (by omega)
  have le : width w+k*(w+1)+64*(w+1)+7≤(3*k+220)*n := by
    unfold width
    rw [show k*(3*n)=3*(k*n) by ring] at small
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  calc
    _ ≤ 8*M*((3*k+220)*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = (8*M*(3*k+220)^2)*n^2 := by ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ h
    _ = n^3 := by ring

theorem charge {M k n w m g : ℕ} (clock : w=2*n+3) (large : ample M k≤n)
    (input : 8*M*(m*m)≤n^3)
    (bound : g≤m+k*(w+1)+64*(w+1)+5) :
    M*Table.price (width w) g≤n^3 := by
  let z := width w+k*(w+1)+64*(w+1)+7
  have fee : 8*M*z^2≤n^3 := allowance clock large
  have weak : width w+g+2≤m+z := by unfold z;omega
  have base : Table.price (width w) g≤2*(m+z)^2 := by
    apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left weak 2))
    unfold Table.price
    nlinarith
  apply (Nat.mul_le_mul_left _ base).trans
  have small : 2*(m+z)^2≤4*(m*m)+4*z^2 := by
    rcases le_total m z with h | h
    · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]; nlinarith
    · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
      rw [e]; nlinarith
  apply (Nat.mul_le_mul_left _ small).trans
  rw [Nat.mul_add]
  rw [show 8*M*(m*m)=2*(M*(4*(m*m))) by ring] at input
  rw [show 8*M*z^2=2*(M*(4*z^2)) by ring] at fee
  omega

theorem raw_charge {G : RawCircuit} {M k n w m : ℕ} (clock : w=2*n+3)
    (large : ample M k≤n) (input : 8*M*(m*m)≤n^3) (wf : G.WellFormed (width w))
    (bound : G.length≤m+k*(w+1)+64*(w+1)+5) : M*G.encode.length≤n^3 :=
  (Nat.mul_le_mul_left M (RawCircuit.encode_length_le _ _ G rfl wf.2)).trans
    (charge clock large input bound)

theorem reduce {P : Packet} {C : RawCircuit} (wf : C.WellFormed (width P.w)) :
    ∃ D : RawCircuit, D.WellFormed (width P.w) ∧ D.length*D.length≤2*C.encode.length ∧
      inv P D=inv P C := by
  obtain ⟨D,w,q,h⟩ := Prune.shrink wf
  refine ⟨D,w,q,?_⟩
  rw [←read_back,←read_back,Raw.equal (P:=P) h]

end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.charge
#print axioms CoastlineQ.Own.raw_charge
#print axioms CoastlineQ.Own.reduce
