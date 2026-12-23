import OriginSpread

/-! The cubic budget uses the native no-guard theorem directly, without the expanded language, a time label, or even a Lock. The sharper finite formula retains width and the actual cost of the two-sided mask. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open KnotRoundTrip.Next.Coast
variable {C : RawCircuit} {j n b : ℕ} {M : TM j} {x : Qualified M}
theorem cubic_exact (wf : C.WellFormed (width (packet M x).w))
    (h : TracePrice.Exact M x C) : (length M x)^3<C.encode.length := by
  obtain ⟨r,heads,bound⟩ := (Own.legal M x).2.space
  obtain ⟨t,f,s,g,y⟩ := (Own.legal M x).2.trace
  apply lt_of_not_ge
  intro cheap
  apply no_guard M x
  refine ⟨C,⟨wf,cheap⟩,fun row _ => ?_⟩
  exact indexedTrace_all_raw_tests _ _ _ _ _ _ _ _
    (inv (packet M x) C) (by decide : 0<2) heads bound s g y h row

def chargeAt (w g e : ℕ) :=
  Table.price w (8*fixCost w g e+14)
theorem cubic_slice (a : b<2^(packet M x).w)
    (wf : C.WellFormed (width (packet M x).w)) :
    (length M x)^3 < chargeAt (width (packet M x).w) (baseCost C)
      (badAt (packet M x) b C).card := by
  obtain ⟨R,w,k,r⟩ := correct_star (Own.legal M x).1.fit a wf
  obtain ⟨G,f,c,s⟩ := reconstruct w r
  apply (cubic_exact f s).trans_le
  apply (RawCircuit.encode_length_le _ _ G rfl f.2).trans
  exact Table.mono (c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ k) _))

/-- Gate budget and edits have different units in the cubic case.
    In particular g may be of order n^(3/2), while e is of order sqrt n. -/
theorem original (wf : C.WellFormed (width (packet M x).w))
    (m : ℕ) (enough : chargeAt (width (packet M x).w) (baseCost C) m≤(length M x)^3) :
    (∀ b<2^(packet M x).w, m<(badAt (packet M x) b C).card) ∧
      2^(packet M x).w*(m+1) ≤ (bothTapes (packet M x) C).card := by
  have each (b) (a : b<2^(packet M x).w) : m<(badAt (packet M x) b C).card := by
    apply lt_of_not_ge
    intro no
    apply Nat.not_le_of_lt (cubic_slice a wf)
    refine (Table.mono ?_).trans enough
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    unfold fixCost
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ no) _
  exact ⟨each,aggregate (Own.legal M x).1.fit each⟩

theorem affordable (y : 1024≤n) {g k : ℕ}
    (small : 32*(g+128*n*(k+1))≤n*Nat.sqrt n) :
    chargeAt (width (2*n+3)) g k ≤ n^3 := by
  let v := width (2*n+3)
  let u := 8*fixCost v g k+14
  have q : 6*v+5≤128*n := by unfold v width;omega
  have l := Nat.mul_le_mul_right k q
  have a : 2*(v+u+2)≤n*Nat.sqrt n := by
    unfold u fixCost
    rw [Nat.mul_add (128*n) k 1,Nat.mul_one] at small
    have r : v≤15*n := by unfold v width;omega
    omega
  have m := Nat.pow_le_pow_left a 2
  rw [mul_pow,mul_pow] at m
  have s := Nat.mul_le_mul_left (n^2) (Nat.sqrt_le n)
  change Table.price v u ≤n^3
  unfold Table.price
  nlinarith

theorem sqrt_each (big : 1024≤length M x)
    (wf : C.WellFormed (width (packet M x).w))
    (gate : 64*baseCost C≤length M x*Nat.sqrt (length M x))
    (e : 8192*(k+1)≤Nat.sqrt (length M x)) :
    (∀ b<2^(packet M x).w, k<(badAt (packet M x) b C).card) ∧
      2^(packet M x).w*(k+1)≤(bothTapes (packet M x) C).card := by
  apply original wf
  rw [Size.clock]
  apply affordable big
  have a := Nat.mul_le_mul_left (length M x) e
  nlinarith

end
end CoastlineQ.Own.Origin
