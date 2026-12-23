import ThirdWide
import VLBinaryWindow

/-! The first clock is a large power of two plus a bounded correction.
Only its right endpoint can see the changed cells. At the squared
clock both endpoints are outside the entire word. -/
namespace Elevator.Third.Wide
open Complexity PNP.TriangleSimulation Cone VerifierLift.Binary
open scoped Classical
noncomputable section

theorem flow_add (x : Line) (a b : ℕ) : flow x (a+b)=flow (flow x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [←Nat.add_assoc,flow,ih];rfl

theorem drift (x : Line) (u : ℤ) (t : ℕ) (i : ℤ) :
    flow (fun j => x (j+u)) t i=flow x t (i+u) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [flow,flow,VerifierLift.Binary.next,VerifierLift.Binary.next,ih,ih,
      show i-1+u=i+u-1 by omega,show i+1+u=i+u+1 by omega]

theorem none_near (x : Line) (t : ℕ) (i : ℤ)
    (quiet : ∀ j : ℤ, i-t ≤ j → j ≤ i+t → x j=0) : flow x t i=0 := by
  induction t generalizing i with
  | zero => exact quiet i (by omega) (by omega)
  | succ t ih =>
    rw [flow,VerifierLift.Binary.next,ih (i-1) (by intros;apply quiet <;> omega),
      ih (i+1) (by intros;apply quiet <;> omega),add_zero]

theorem shifted (x : Line) {H r : ℕ} {k : ℕ} (p : H=2^k) (lt : r < H)
    (left : ∀ i : ℤ, i < 0 → x i=0) :
    val (H+r) x=val r (fun j => x (j+H)) := by
  change flow x (H+r) 0=_
  rw [Nat.add_comm H,flow_add,←val,p,VerifierLift.Binary.power,←p,none_near _ _ _
    (by intros;apply left;omega),zero_add]
  simpa only [val,zero_add] using (drift x (H:ℤ) r 0).symm

theorem outside (x : Line) {H r : ℕ} {k : ℕ} (p : H=2^k) (large : 4096≤H) (lt : r≤280)
    (bounds : ∀ i : ℤ, i < 0 ∨ (H:ℤ)+r < i → x i=0) :
    val ((H+r)^2) x=0 := by
  let d := 2*H*r+r*r
  have pow : H*H=2^(k+k) := by rw [pow_add,p]
  have e : (H+r)^2=H*H+d := by unfold d;ring
  have a : 4096*H≤H*H := Nat.mul_le_mul_right H large
  have b : 2*H*r≤2*H*280 := Nat.mul_le_mul_left _ lt
  have c : r*r≤280*280 := Nat.mul_le_mul lt lt
  have l : d+H+r < H*H := by unfold d;omega
  rw [e,shifted _ pow (by omega) (fun i q => bounds i (.inl q)),val]
  apply none_near
  intro j lo hi
  apply bounds
  right
  omega

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.shifted
#print axioms Elevator.Third.Wide.outside
