import TicketDigits

/-! One unmodified public number suffices. Read a block of bits
from the rank, including after integer rounding below half a unit.
A successful responder, on the other hand, can have zero second
charge on every input, independently of this rank. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

open Positive.Lap (precision ledger fullPrice)
open SlotSpace (beta returnMap)
variable {f : W → W}

def unpack (x : W) (r : ℕ) := (base x - (r/unit x)%base x)%base x
def second (x : W) (f : W → W) := (ledger f x).second.price (precision x)

theorem small (x : W) : assignments x<base x :=
  (cap x).trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by have := (bounds x).2;omega))

private theorem recover {m a b : ℕ} (h : b<m) (p : m∣a+b) : (m-a%m)%m=b := by
  have e : a%m+b%m=(a+b)%m+if a%m+b%m<m then 0 else m := Nat.mod_add_mod_eq
  rw [Nat.mod_eq_zero_of_dvd p,Nat.mod_eq_of_lt h] at e
  split at e
  · have j : a%m=0 ∧ b=0 := by omega
    rw [j.1,j.2,Nat.sub_zero,Nat.mod_self]
  rw [show m-a%m=b from by omega,Nat.mod_eq_of_lt h]

theorem decode_rank (x : W) : unpack x (rank x)=assignments x :=
  recover (small _) (factor x).2

theorem decode_close {r : ℕ}
    (a : 2*r<2*rank x+unit x) (b : 2*rank x<2*r+unit x) :
    unpack x (r+unit x/2)=assignments x := by
  obtain ⟨n,g⟩ := (factor x).1
  have p : 0<unit x := by unfold unit;positivity
  have q : (r+unit x/2)/unit x=n := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm];omega
    · rw [Nat.add_mul,one_mul,Nat.mul_comm n];omega
  rw [←decode_rank,unpack,unpack,g,Nat.mul_div_cancel_left _ p,q]

theorem amount (x : W) (f : W → W) :
    second x f=if x∈solved f then 0 else precision x*rank x := by
  have t := (Positive.Lap.settle f x).2.2.2.2.1
  have e := SlotSpace.active_count x f
  have s := SlotSpace.active_count x Positive.self
  have h : x∉solved Positive.self := mt (Positive.self_test _ _).mp (Positive.Lap.outside _)
  rw [ite_eq_right h] at s
  rw [second,t,e,←s,rank];split <;> simp

theorem bill (x : W) : second x Positive.self=precision x*rank x := by
  have h : x∉solved Positive.self := mt (Positive.self_test _ _).mp (Positive.Lap.outside _)
  rw [amount,ite_eq_right h]

theorem calibration (x : W) (f : W → W) :
    (4*precision x∣second x f) ∧ (second x f=0 ∨ 288≤second x f) ∧ second x f≠48 := by
  have low : 72≤precision x := by unfold precision span;omega
  have d : 4*precision x∣second x f := by
    rw [amount];split
    · exact dvd_zero _
    rw [mul_comm 4]
    exact mul_dvd_mul_left _ (divisible _)
  have l : second x f=0 ∨ 288≤second x f :=
    or_iff_not_imp_left.mpr fun t => le_trans (by omega : 288≤4*precision x)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero t) d)
  exact ⟨d,l,by omega⟩

theorem inputs (c : Positive.compiled x y) :
    unpack x (beta (returnMap x y))=assignments x ∧
    unpack x (second x Positive.self/precision x)=assignments x ∧
    (ledger Positive.self x).total (precision x)=fullPrice x := by
  have h : 0<precision x := by unfold precision span;omega
  rw [exact c,bill,Nat.mul_div_cancel_left _ h]
  exact ⟨decode_rank x,decode_rank x,(Positive.Lap.settle _ _).2.2.2.2.2.1⟩

end
end KnotRoundTrip.Next.Tickets
