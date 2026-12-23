import MiddleExpand
import Complexitylib.Classes.NP.Reduction
import Complexitylib.Classes.P.Range

/-!
Uniform polynomial generation of the complete, ordinary exact-3
instance from the visible P board. The generating map is total and
has no access to any state preceding the P board.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

theorem write_lit {idx : W → ℕ} {b : W → Bool} {c : W → Clause}
    (hp : UnaryFn idx) (hb : FPPred (fun z => b z=true))
    (rest : (fun z => Clause.encode (c z))∈FP) :
    (fun z => Clause.encode (⟨b z,idx z⟩ :: c z))∈FP := by
  have sign : (fun z => [b z,b z])∈FP := by
    apply mem_FP_of_eq (hb.ite_mem_FP (constFn_mem_FP [true,true]) (constFn_mem_FP [false,false]))
    intro z;cases b z <;> rfl
  have run := ((UnaryFn.const 2).mul hp).mem_FP
  have pre := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP sign run) (constFn_mem_FP [false,true])
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP pre rest) ?_
  intro z; exact (Clause.encode_cons' ⟨b z,idx z⟩ (c z)).symm

theorem write_clause {idx : W → ℕ} {a b c : W → Bool} {f : W → CNF}
    (hp : UnaryFn idx) (ha : FPPred (fun z => a z=true))
    (hb : FPPred (fun z => b z=true)) (hc : FPPred (fun z => c z=true))
    (tail : (fun z => CNF.encode (f z))∈FP) :
    (fun z => CNF.encode (clause (idx z) (a z) (b z) (c z) :: f z))∈FP := by
  have empty : (fun _ : W => Clause.encode [])∈FP := constFn_mem_FP _
  have part := write_lit hp ha (write_lit hp hb (write_lit hp hc empty))
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP part (constFn_mem_FP [true,false])) tail

theorem write_guards {w : W → W} (inFP : w∈FP) {idx : W → ℕ} (hp : UnaryFn idx)
    {f : W → CNF} (tail : (fun z => CNF.encode (f z))∈FP) :
    (fun z => CNF.encode (guards (state (w z)) (idx z) ++ f z))∈FP := by
  have a : FPPred (fun z => (!(state (w z)).1)=true) :=
    ((flag_fp false).comp inFP).not.of_iff (fun _ => by simp [allow])
  have b : FPPred (fun z => (state (w z)).2=true) := (flag_fp true).comp inFP
  have t : FPPred (fun _ : W => true=true) := FPPred.const _
  have n : FPPred (fun _ : W => false=true) := FPPred.const _
  exact write_clause hp t t a (write_clause hp n n b tail)

theorem block_fp : (fun z => (block (pairFst z) (pairSnd z).length).encode)∈FP := by
  have idx : UnaryFn (fun z => index (pairFst z) (pairSnd z).length) :=
    UnaryFn.ite (mode_fp.comp pairFst_mem_FP) (UnaryFn.const 0) (UnaryFn.index.add (UnaryFn.const 1))
  have empty : (fun _ : W => CNF.encode [])∈FP := constFn_mem_FP _
  have job := write_clause idx (at_fp false) (at_fp true) (at_fp true) empty
  exact write_guards pairFst_mem_FP idx job

theorem generate : (fun z => (expand z).encode)∈FP := by
  have raw := flatMap_range_mem_FP block_fp size_fp.mem_FP
  have slots : (fun z => CNF.encode ((List.range (size z)).flatMap (block z)))∈FP := by
    refine mem_FP_of_eq raw ?_
    intro z
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
    generalize List.range (size z) = l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.flatMap_cons,CNF.encode_append,ih]
  exact write_guards id_mem_FP (UnaryFn.const 0) slots

theorem reduction : language ≤ₚ ThreeSAT.language :=
  ⟨_,generate,fun z => (answer z).symm⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.generate
#print axioms Elevator.Middle.reduction
