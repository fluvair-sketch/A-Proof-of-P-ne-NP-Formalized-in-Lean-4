import ScopeColumn
import ScopeOrder

/-! Complexity classification on all binary strings. The P input is always the existing public question object. Both reverse printers work unconditionally. Only preparing the full semantic observation from arbitrary 3-SAT uses the collapse premise. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

theorem value_fp (eq : P=NP) (b : Bool) :
    FPPred (fun z => value (pairFst z) (pairSnd z).length b) := by
  have y := UnaryFn.index.div (UnaryFn.const 2)
  have k := FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  exact (k.and (Overall.entry_fp eq pairFst_mem_FP y b)).or
    (k.not.and ((FPPred.const (b=false)).or (lookup_fp eq pairFst_mem_FP y)))
theorem column_fp (eq : P=NP) (b : Bool) : (fun z => column z b)∈FP := by
  have v := (value_fp eq b).not.flag_mem_FP
  unfold column Assignment.ofFn
  apply bitwise_mem_FP (volume_fp (width_fp eq)).mem_FP v
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]

theorem cost : compress∈FP ↔ P=NP := by
  refine ⟨calibrated,fun eq => ?_⟩
  have q : FPPred (fun x => x∈ThreeSAT.language) :=
    exists_decisionFn_of_mem_P (eq.symm ▸ ThreeSAT.language_mem_NP)
  exact mem_FP_of_eq (q.ite_mem_FP
    (Overall.print_fp (column_fp eq false) (column_fp eq true)) (constFn_mem_FP Overall.dead))
    (fun z => (computed z).symm)

theorem uniform :
    NPComplete ThreeSAT.language ∧ Elevator.Middle.language∈P ∧
    (compress∈FP ↔ P=NP) ∧
    (∀ d, (fun z => (reverse d z).encode)∈FP) ∧
    (∀ x, Elevator.Middle.asks (compress x) ↔ x∈ThreeSAT.language) ∧
    (∀ x y, compress x=compress y ↔ same (source x) (source y)) ∧
    (∀ x d, (reverse d (compress x)).Is3CNF ∧
      same (reverse d (compress x)) (source x) ∧
      compress (reverse d (compress x)).encode=compress x) ∧
    (∀ x l, same (run (source x) l) (source x) ∧ middle (run (source x) l)=compress x) ∧
    (∀ x, x∈ThreeSAT.language → (compress x).length=12+48*(width (source x))^3) ∧
    (∀ x, x∉ThreeSAT.language → compress x = Overall.dead) :=
  ⟨ThreeSAT.NPComplete_language,Elevator.Middle.in_P,cost,both_fp,problem,coding,
    fun x d => ⟨type_reverse _ _,fun a => (reverses _ _ a).trans (restored x a),replay x d⟩,
    fun x l => (repeated (good x) l).2,
    fun x g => length (good x) ((live_source x).mpr g),
    fun x g => dead (good x) (mt (live_source x).mp g)⟩

end
end KnotRoundTrip.Next.Scope
