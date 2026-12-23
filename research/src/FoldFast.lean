import FoldPeak
import FoldRecode

/-! A positive solution and the maximum on the warm board can
be computed from the entire new input, including its two columns.
The same candidate is optimal on the cold board exactly when
the internal challenge has no solution. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

def anchor (z : W) := if clean z then key z else Shores.repeated (emit false z) false
theorem length_fp : UnaryFn L :=
  (UnaryFn.length (Expand.fast false)).add (UnaryFn.const 1)
theorem top_bit : FPPred (fun x => top (pairFst x) (pairSnd x).length=true) := by
  have j := size_fp.comp pairFst_mem_FP
  have i := UnaryFn.index
  have v := (FPPred.getBit (mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp true)) i).not
  have h := (FPPred.eq i ((UnaryFn.const 2).add j)).not
  refine (Fence.branch (FPPred.lt i j) v h).of_iff fun z => ?_
  split
  · rename_i q;rw [at_prefix _ q];simp [Overall.best,Assignment.get]
  rename_i q
  by_cases b : (pairSnd z).length=2+N (pairFst z)
  · rw [b,top_fails];simp
  rw [outside (le_of_not_gt q) b];exact iff_of_true b rfl

theorem ticket_fp : ticket∈FP := by
  unfold ticket Assignment.ofFn
  apply bitwise_mem_FP length_fp.mem_FP top_bit.flag_mem_FP
  intro z j
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  cases top z j <;> rfl
theorem key_fp : key∈FP := Carrier.address_fp (Expand.fast _) ticket_fp

theorem feasible (z : W) (d : Bool) :
    ThreeSAT.Witness (emit d z) (ticket z) ↔ clean z :=
  ⟨fun h => (Expand.truth _ _).mp ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,h⟩),
    fun t => ticket_ok t _⟩

theorem clean_fp : FPPred clean := by
  have v : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (v.comp (mem_FP_pair (Expand.fast false) ticket_fp)).of_iff
    (fun z => (mem_pairLang_pair _ _ _).trans (feasible z _))

theorem anchor_fp : anchor∈FP := by
  have c := mem_FP_comp (Expand.fast false) (Shores.repeated_fp false)
  exact clean_fp.ite_mem_FP key_fp c

theorem fallback (t : ¬clean z) (d : Bool) :
    Thread.best (emit d z) (Shores.repeated (emit d z) false) := by
  obtain ⟨a,h,_⟩ := Thread.max_unique (emit d z)
  have p := mt (Thread.answer h).1.mp (mt (Expand.truth z d).mp t)
  have e := h.1.2.resolve_right (fun v => p v.1)
  exact e ▸ h
theorem at_anchor (d : Bool) (z : W) :
    Thread.best (emit d z) (anchor z) ↔ ¬(d=true ∧ trigger z) := by
  by_cases v : clean z
  · rw [anchor,ite_eq_left v];exact peak v d
  have k : anchor z=Shores.repeated (emit d z) false := by
    rw [anchor,ite_eq_right v,Shores.repeated,Shores.repeated,span,span,length d]
  rw [k]
  exact iff_of_true (fallback v d) (fun t => v t.2.1)
theorem warm (z : W) : Thread.best (emit false z) (anchor z) :=
  (at_anchor _ _).mpr (fun h => Bool.false_ne_true h.1)
theorem cold (z : W) : Thread.best (emit true z) (anchor z) ↔ ¬trigger z :=
  (at_anchor _ _).trans (not_congr (and_iff_right rfl))
theorem valid_both (d : Bool) (z : W) : candidate (emit d z) (anchor z) := by
  by_cases q : clean z
  · rw [anchor,ite_eq_left q];exact (fixed q d).1
  exact ((at_anchor _ _).mpr (fun e => q e.2.1)).1
def question : Language := {z | trigger z}
theorem hard : NPComplete question := by
  let f : W → W := fun z => if clean z then Elevator.Middle.col false z else Twin.impossible
  have p : f∈FP := clean_fp.ite_mem_FP (Elevator.Middle.col_fp false) (constFn_mem_FP _)
  have e : question=f ⁻¹' SAT.language := by
    ext z;by_cases q : clean z <;> simp [question,trigger,q,f,Twin.no]
  refine ⟨?_,SAT.NPHard_language.of_reduction ⟨Overall.fixed,Overall.fixed_fp,fun w => (special w).symm⟩⟩
  rw [e];exact mem_NP_preimage p SAT.language_mem_NP
end
end KnotRoundTrip.Next.Overall.Fold
