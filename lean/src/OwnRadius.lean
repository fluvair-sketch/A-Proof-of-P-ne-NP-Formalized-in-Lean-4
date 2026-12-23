import OwnTime

/-! The origin radius and exact exponential deadline of the
real qualified packet. The polynomial prefix used below always
lies within that deadline and the original head fields. -/
namespace CoastlineQ.Own.Size
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j) (x : Qualified A)

theorem clock : (packet A x).w=2*length A x+3 := rfl

theorem radius :
    compactPacketRadius 2 (encodeDesc (machine A)) (Shore.total A x.val) = length A x+1 :=
  (Coast.Native.original_width (total:=Shore.total A x.val) _
    (Coast.Native.room (machine A))).1

theorem deadline : (packet A x).d=2^(2*length A x+2) :=
  congrArg (fun n => (2:ℕ)^n) (Coast.Native.original_width (total:=Shore.total A x.val) _
    (Coast.Native.room (machine A))).2.1

theorem initial : Coast.Native.metaAtMost (length A x+1) (Coast.Native.viewMeta (packet A x).cfg) := by
  rw [←radius A x]
  exact fixedNativeRadius_heads A 2 (Shore.suffix x.val)

theorem spare : length A x+1+(packet A x).d<2^(packet A x).w := by
  rw [deadline,clock]
  have t : length A x+1<2^(2*length A x+2) :=
    lt_of_le_of_lt (by omega : length A x+1≤2*length A x+2) Nat.lt_two_pow_self
  rw [show 2*length A x+3=(2*length A x+2)+1 by omega,pow_succ (2:ℕ) (2*length A x+2)]
  omega

def width (n : ℕ) := n*Nat.sqrt n

theorem square (n : ℕ) : (width n)^2≤n^3 := by
  rw [width,mul_pow]
  calc
    _ ≤ n^2*n := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = n^3 := by ring

theorem fits : width (length A x)<(packet A x).d := by
  rw [deadline,show 2*length A x+2=length A x+(length A x+2) by omega,pow_add]
  have h : Nat.sqrt (length A x)<2^(length A x+2) :=
    (Nat.sqrt_le_self _).trans_lt ((by omega : length A x≤length A x+2).trans_lt Nat.lt_two_pow_self)
  exact (Nat.mul_le_mul_left _ h.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _))

theorem room {H : ℕ} (h : H≤width (length A x)) :
    length A x+1+H<2^(packet A x).w :=
  (Nat.add_le_add_left (h.trans (fits A x).le) _).trans_lt (spare A x)

end
end CoastlineQ.Own.Size
#print axioms CoastlineQ.Own.Size.initial
#print axioms CoastlineQ.Own.Size.fits
#print axioms CoastlineQ.Own.Size.room
