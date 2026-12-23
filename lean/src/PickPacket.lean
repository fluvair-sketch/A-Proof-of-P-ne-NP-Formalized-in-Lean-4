import PickStream
import PickExact

/-! Serializing the packet uses no SAT calls. At a given length every
formula has the same valid packet, even though the candidate differs. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

def entryBits (e : DescEntry) := (e.syms 1++[Γw.blank]).flatMap Γw.encode
def initialBits := (bitsToSyms (Nat.toBits 1 0) ++ [Γw.blank] ++
  bitsToSyms (Nat.toBits 1 1) ++ [Γw.blank] ++
  (table.flatMap fun e => e.syms 1 ++ [Γw.blank])).flatMap Γw.encode
def more := entryBits (line .blank .blank .blank)
theorem run_length (n : ℕ) :
    (List.replicate n (line .blank .blank .blank)).flatMap entryBits =
    (List.range n).flatMap fun _ => more := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatMap_cons,List.range_succ_eq_map,List.flatMap_cons,
      List.flatMap_map,ih];rfl
theorem bits (n : ℕ) :
    encodeDesc (desc n)=initialBits++((List.range n).flatMap fun _ => more)++Γw.blank.encode := by
  rw [←run_length]
  unfold entryBits
  simp only [encodeDesc,desc,TMDesc.syms,List.flatMap_append,List.flatMap_singleton,
    initialBits,List.append_assoc,List.flatMap_assoc]
theorem filled : (fun x : Bits => encodeDesc (desc x.length))∈FP := by
  have e := flatMap_range_mem_FP (constFn_mem_FP more) id_mem_FP
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP initialBits) e)
    (constFn_mem_FP Γw.blank.encode)) fun x => (bits _).symm
theorem stamped : (fun x : Bits => page x.length)∈FP :=
  mem_FP_pair filled (bits_mem_FP (UnaryFn.length filled))
theorem clock : UnaryFn (fun x : Bits => arity x.length) :=
  ((UnaryFn.const 2).mul (UnaryFn.length stamped)).add (UnaryFn.const 3)
theorem sent : candidate∈FP :=
  (all (f:=stream) scan (UnaryFn.length id_mem_FP)).code clock
theorem packed : point∈FP := mem_FP_pair stamped sent
theorem uniform : input∈FP := mem_FP_comp ThreeSAT.reduction_mem_FP packed

end
end KnotRoundTrip.Next.Shore.Pick
