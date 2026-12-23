import OwnTraceEval

/-! Sixteen neighboring lengths for each packet. Removing the short
tag and its declared padding leaves the full expansion suffix available
for the bounded trace computation. -/
namespace CoastlineQ.Own.TraceEval
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits Meta Addr Ink NativeFits ActualTraceInv query)
noncomputable section

def head (r : ℕ) := Nat.toBits 4 r ++ List.replicate r false
theorem head_length (r : ℕ) : (head r).length = 4+r := by
  rw [head,List.length_append,Nat.length_toBits,List.length_replicate]

def strip (y : Bits) :=
  pair ((pairFst y).drop (4 + Nat.fromBits ((pairFst y).take 4))) (pairSnd y)
def Y : Language := {y | strip y ∈ L}
def Whole : Language := {x | Expand.page 1 x ∈ Y}

theorem stripFP : strip ∈ FP := by
  have word := take_mem_FP pairFst_mem_FP (UnaryFn.const 4)
  have val : UnaryFn (fun y => Nat.fromBits ((pairFst y).take 4)) := by
    have read := UnaryFn.fromBitsLE_min (mem_FP_comp word reverse_mem_FP) (UnaryFn.const 16)
    apply read.of_eq
    intro y
    simp only [Function.comp_apply,Nat.fromBitsLE,List.reverse_reverse]
    apply min_eq_left
    exact (Nat.fromBits_lt_pow_length _).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (List.length_take_le 4 (pairFst y)))
  exact mem_FP_pair (drop_mem_FP pairFst_mem_FP ((UnaryFn.const 4).add val)) pairSnd_mem_FP

theorem pad_mem : Y ∈ Complexity.P := mem_P_preimage stripFP mem_P

theorem strip_page (r : ℕ) (hr : r<16) (x : Bits) :
    strip (Expand.page 1 (head r ++ x)) =
      pair x (List.replicate (2^(head r ++ x).length) false) := by
  have tag : ((head r ++ x).take 4) = Nat.toBits 4 r := by
    rw [head,List.append_assoc,List.take_left' (Nat.length_toBits _ _)]
  rw [strip,Expand.left,tag,Nat.fromBits_toBits (by exact hr : r<2^4),
    List.drop_left' (head_length r),Expand.page,pairSnd_pair,Nat.div_one]

variable {j : ℕ} (A : TM j) (pad : ℕ)

theorem pad_length (r t : ℕ) (m : Meta (machine A).toTM.Q) (a : Addr) (v : Ink) :
    (head r ++ pair (Shore.page A pad) (query (machine A) (Shore.span A pad) t m a v)).length =
      16*(Shore.page A pad).length+33+r := by
  rw [List.length_append,head_length,pair_length,Coast.Native.fixed,Coast.Native.width,Shore.time_level]
  omega

theorem pad_iff (r : ℕ) (hr : r<16) {t : ℕ} {m : Meta (machine A).toTM.Q} {a : Addr} {v : Ink}
    (bounds : NativeFits (Shore.span A pad) t m a) :
    head r ++ pair (Shore.page A pad) (query (machine A) (Shore.span A pad) t m a v) ∈ Whole ↔
      ActualTraceInv (machine A).toTM (rawCompilerCheckpoint A (Shore.suffix pad)) t m a v := by
  let z := pair (Shore.page A pad) (query (machine A) (Shore.span A pad) t m a v)
  change strip (Expand.page 1 (head r ++ z)) ∈ L ↔ _
  rw [strip_page r hr]
  apply on_input A pad _ _ _ bounds
  · rw [packetOf,pairFst_pair]
    exact pairFst_pair _ _
  · rw [request,pairFst_pair]
    exact pairSnd_pair _ _
  · rw [pair_length,List.length_replicate]
    apply le_trans _ (Nat.le_add_left _ _)
    apply Nat.pow_le_pow_right (by decide)
    unfold z
    rw [List.length_append,pair_length,Coast.Native.fixed,Coast.Native.width]
    omega

end
end CoastlineQ.Own.TraceEval
#print axioms CoastlineQ.Own.TraceEval.pad_mem
#print axioms CoastlineQ.Own.TraceEval.pad_length
#print axioms CoastlineQ.Own.TraceEval.pad_iff
