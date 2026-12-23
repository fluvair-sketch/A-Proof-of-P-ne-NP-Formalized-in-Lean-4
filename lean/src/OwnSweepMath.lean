import Complexitylib.Classes.Containments.Internal.BinArith
import PNPBlueprint.SingleClockVirtualOwnArmsFP

/-! Unsigned arithmetic on the big-endian fields of the native query.
Only bit lengths are converted to unary. The two operands are padded
to a common width with one extra carry bit before little-endian addition. -/
namespace CoastlineQ.Own.Sweep
open Complexity
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section

variable {a b c : List Bool → List Bool}

theorem le_fp (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred (fun z => Nat.fromBits (a z) ≤ Nat.fromBits (b z)) :=
  (binaryWordLE_FP ha hb).of_iff (fun _ => binaryWordLE_exact _ _)

private def padded (w : ℕ) (v : List Bool) := (leftPad w v).reverse

private theorem padded_eq (v : List Bool) {w : ℕ} (h : v.length ≤ w) :
    (padded w v).length = w ∧ binValLE (padded w v) = Nat.fromBits v := by
  have fit := (Nat.fromBits_lt_pow_length v).trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [padded,leftPad_toBits v h,List.length_reverse,Nat.length_toBits,
    binValLE_eq_fromBitsLE,Nat.fromBitsLE,List.reverse_reverse,Nat.fromBits_toBits fit]
  exact ⟨rfl,rfl⟩

def plus (u v : List Bool) : List Bool :=
  let w := max u.length v.length + 1
  (addBits (padded w u) (padded w v)).reverse

theorem plus_eq (u v : List Bool) :
    Nat.fromBits (plus u v) = Nat.fromBits u + Nat.fromBits v := by
  let n := max u.length v.length
  have small (a : List Bool) (h : a.length ≤ n) : Nat.fromBits a < 2^n :=
    (Nat.fromBits_lt_pow_length a).trans_le (Nat.pow_le_pow_right (by decide) h)
  have x := small u (le_max_left _ _)
  have y := small v (le_max_right _ _)
  obtain ⟨ul,uv⟩ := padded_eq u (w := n+1) ((le_max_left _ _).trans (Nat.le_succ n))
  obtain ⟨vl,vv⟩ := padded_eq v (w := n+1) ((le_max_right _ _).trans (Nat.le_succ n))
  have fit : binValLE (padded (n+1) u) + binValLE (padded (n+1) v) <
      2^(padded (n+1) u).length := by
    rw [ul,uv,vv,pow_succ]
    omega
  have result := binValLE_addBits _ _ (vl.trans ul.symm) fit
  rw [uv,vv,binValLE_eq_fromBitsLE] at result
  exact result

theorem plus_fp (ha : a ∈ FP) (hb : b ∈ FP) : (fun z => plus (a z) (b z)) ∈ FP := by
  have w : UnaryFn (fun z => max (a z).length (b z).length + 1) :=
    ((UnaryFn.length ha).max (UnaryFn.length hb)).add (UnaryFn.const 1)
  have u := mem_FP_comp (leftPad_mem_FP w ha) reverse_mem_FP
  have v := mem_FP_comp (leftPad_mem_FP w hb) reverse_mem_FP
  have add := mem_FP_comp (addBitsFn_mem_FP u v) reverse_mem_FP
  exact add

theorem sum_fp (ha : a ∈ FP) (hb : b ∈ FP) (hc : c ∈ FP) :
    FPPred (fun z => Nat.fromBits (a z) + Nat.fromBits (b z) = Nat.fromBits (c z)) := by
  have sum := plus_fp ha hb
  apply ((le_fp sum hc).and (le_fp hc sum)).of_iff
  intro z
  rw [plus_eq]
  exact le_antisymm_iff.symm

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.le_fp
#print axioms CoastlineQ.Own.Sweep.plus_eq
#print axioms CoastlineQ.Own.Sweep.plus_fp
#print axioms CoastlineQ.Own.Sweep.sum_fp
