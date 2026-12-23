import CubeWireSlot

/-! An ordinary P predicate of the explicit pair (packet, code).  Its
position calculation uses the terminated unary gate count. It does not
know the source machine, a table, the erased address, or an advice bit. -/
namespace KnotRoundTrip.Next.Saturation.Wire
open Complexity Complexity.CircuitCode Coast.Native
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section

theorem count_fp {f : W → W} (fp : f∈FP) : UnaryFn (fun s => digits (f s)) := by
  have i := UnaryFn.index.add (UnaryFn.const 1)
  have cut := take_mem_FP (mem_FP_comp pairFst_mem_FP fp) i
  have test := nativeStepWordEq_FP cut (i.replicate_mem_FP true)
  apply ((UnaryFn.length fp).count test).of_eq
  intro s
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

def printed (p c : W) := c[readIndex (2*p.length+3) c]?.getD false
def language : Language := {v | printed (pairFst v) (pairSnd v)=true}

theorem fp : language∈Complexity.P := by
  let w := fun v : W => 2*(pairFst v).length+3
  have field : UnaryFn w :=
    ((UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 3)
  have length : UnaryFn (fun v => width (w v)) :=
    ((UnaryFn.const 7).mul field).add (UnaryFn.const 6)
  have pos : UnaryFn (fun v => offset (w v)) :=
    ((UnaryFn.const 5).mul field).add (field.add (UnaryFn.const 1))
  have s := (count_fp pairSnd_mem_FP).sub (UnaryFn.const 2)
  have start := ((s.sub (UnaryFn.const 1)).add (s.add length)).add (UnaryFn.const 5)
  have run := (length.sub pos).mul ((((s.add (UnaryFn.const 0)).add length).add pos).add (UnaryFn.const 4))
  have spot := ((UnaryFn.length pairSnd_mem_FP).sub (start.add run)).add (UnaryFn.const 2)
  exact (FPPred.getBit pairSnd_mem_FP spot).mem_P

end
end KnotRoundTrip.Next.Saturation.Wire
