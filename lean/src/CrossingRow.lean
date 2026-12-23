import ShoreOffice
import PickExact

/-! The very same row is well-formed on both sides of an equal-length transition, even when the descriptions differ. This uses the physical prefix parser, not padding or a fresh row translator. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety
open Complexity.Cobham
theorem low (z : Bits) : rawStepPrefixWidth z≤z.length := by
  rw [rawStepPrefixWidth,length_findFirst]
  apply le_trans (Finset.sum_le_sum (g:=fun _ => 1) ?_) _
  · intro i _;split <;> decide
  simp

theorem dim (h : p∈Shore.dom) :
    Shore.width p=Coast.Native.trialBitLength 2 (2*p.length+3) := by
  have eq : p=pair (pairFst p) (pairSnd p) := h.1
  let a := pairFst p
  let b := pairSnd p
  have k : p.length=2*a.length+2+b.length := (congrArg List.length eq).trans (pair_length a b)
  have z : (pair a b).length=p.length := congrArg List.length eq.symm
  change Coast.Native.trialBitLength 2 (uniformShortClockWidth (rawStepPrefixWidth a) 2 a b)=_
  apply congrArg
  have u := low a
  rw [uniformShortClockWidth,uniformShortClockExp,compactPacketRadius,z]
  omega

theorem one_width (h : p∈Shore.dom) (f : y∈Shore.Q) (m : p.length=y.length) :
    Shore.width p=Shore.width y := by
  rw [dim h,dim ((Shore.original _).mp f).1,m]

theorem typed_both (h : p∈Shore.dom) (f : y∈Shore.Q) (m : p.length=y.length)
    (g : Coast.Good Shore.body Shore.width y c)
    (len : r.length=Shore.width p) :
    r.length=Shore.width y ∧ Shore.rawTest y c r=[true] := by
  have e := len.trans (one_width h f m)
  exact ⟨e,((Shore.applies ..).mp (g r e)).2⟩

end
end KnotRoundTrip.Next.Crossing
