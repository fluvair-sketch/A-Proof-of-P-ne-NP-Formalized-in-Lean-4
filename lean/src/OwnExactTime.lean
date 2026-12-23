import OwnScanGuard
import OwnMeter
import OwnDensity

/-! Counting constant-cost queries after the two parts of the
clock have been decoded. This arithmetic does not assume a
particular circuit implementation. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open scoped Classical
noncomputable section

variable {n t j w R T b y k K G u : ℕ}

def half (j n t w : ℕ) := min w (Charge.span j n t).size
def rail (j n t w : ℕ) := min (Charge.span j n t) (2^w-1)

theorem scale (n j t : ℕ) : n+1≤Charge.span j n t := by
  have positive : 0<Charge.coef j := by unfold Charge.coef;positivity
  exact (by omega : n+1≤n+t+1).trans (Nat.le_mul_of_pos_left _ positive)

theorem time_fits (clock : w=2*n+3) (le : T≤Charge.steps j n t)
    (trueTime : T<2^w) :
    T<2^(half j n t w+half j n t w) ∧
    rail j n t w<2^(half j n t w) ∧
    n<2^(half j n t w) ∧ 2^(half j n t w)≤2*Charge.span j n t+1 := by
  let r := Charge.span j n t
  have a : n<r := scale n j t
  have b : r<2^r.size := Nat.lt_size_self _
  have height : n<2^w := lt_of_le_of_lt (by omega : n≤w) Nat.lt_two_pow_self
  have bound : 2^(half j n t w)≤2*r+1 := by
    have q := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (min_le_right w r.size)
    have f := Bus.small_size r
    change 2^(min w r.size)≤_
    omega
  change T<2^(min w r.size+min w r.size) ∧
    min r (2^w-1)<2^(min w r.size) ∧ n<2^(min w r.size) ∧ _
  refine ⟨?_,?_,?_,bound⟩
  · rcases le_total w r.size with h|h
    · rw [min_eq_left h];exact trueTime.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [min_eq_right h,pow_add]
    have p : Charge.coef j≤(Charge.coef j)^2 := by
      rw [pow_two];exact Nat.le_mul_of_pos_right _ (by unfold Charge.coef;positivity)
    have e : Charge.steps j n t≤r*r := by
      change Charge.coef j * (n+t+1)^2≤(Charge.coef j*(n+t+1))*(Charge.coef j*(n+t+1))
      exact (Nat.mul_le_mul_right _ p).trans_eq (by ring)
    exact (le.trans e).trans_lt (Nat.mul_self_lt_mul_self b)
  · rcases le_total w r.size with h|h
    · rw [min_eq_left h];omega
    rw [min_eq_right h];omega
  · rcases le_total w r.size with h|h
    · rw [min_eq_left h];exact height
    rw [min_eq_right h];omega

def coeff (k j : ℕ) := 2*(k*(6+4*Charge.coef j)+29)
theorem invoice (clock : w=2*n+3) (small : 2^b≤2*Charge.span j n t+1)
    (area : R≤Charge.span j n t) (events : y≤Charge.span j n t)
    (fee : G≤k*(w+2^b+R+y+1)) :
    Table.price (Native.width w) G≤(coeff k j*(n+t+1))^2 := by
  let z := n+t+1
  have total : w+2^b+R+y+1≤(6+4*Charge.coef j)*z := by
    unfold Charge.span at small area events
    unfold z;rw [Nat.add_mul,Nat.mul_assoc];omega
  have weight := fee.trans (Nat.mul_le_mul_left _ total)
  rw [←Nat.mul_assoc] at weight
  have key : Native.width w+G+2≤(k*(6+4*Charge.coef j)+29)*z := by
    unfold Native.width
    unfold z at weight ⊢
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ 2*(Native.width w+G+2)^2 := by unfold Table.price;nlinarith
    _ ≤ 2*((k*(6+4*Charge.coef j)+29)*z)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left key _)
    _ ≤ _ := by unfold coeff z;rw [Nat.mul_assoc];nlinarith

theorem absorb (big : (3*K+1)^2≤n) (cost : Size.width n<K*(n+t+1)) :
    Size.width n<3*K*t := by
  have pos : 0<n := lt_of_lt_of_le (by positivity) big
  have root := Nat.le_sqrt'.mpr big
  have more : n<t := by
    by_contra! le
    apply Nat.not_le_of_lt cost
    calc
      _ ≤ K*(3*n) := Nat.mul_le_mul_left _ (by omega)
      _ = n*(3*K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact cost.trans_le ((Nat.mul_le_mul_left K (by omega : n+t+1≤3*t)).trans_eq (by ring))

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.time_fits
#print axioms CoastlineQ.Own.Plain.invoice
#print axioms CoastlineQ.Own.Plain.absorb
