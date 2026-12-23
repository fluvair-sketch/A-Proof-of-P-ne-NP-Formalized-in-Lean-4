import MiddleSource

/-!
The original task includes its quantifier. On the source side a
direction is possible when a genuine 3-SAT witness continues the
original prefix. On the middle side it is just an enabled direction
on the completely readable board. The suffix describing the question
is copied unchanged.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section

def old (m : State) := pair (left m).encode []
def install (m : State) (t : W) := pair (old m) t
def neutral : W := jobs false [false] [true]
def embed (x : W) := pair (pair x []) neutral

theorem realize (m : State) : possibilities (old m)=m := by
  have h (b : Bool) : branch (old m) b ↔ allow m b=true := by
    rw [branch,old,pairFst_pair,pairSnd_pair]
    exact left_bit m b
  have e (b : Bool) := Bool.eq_iff_iff.mpr ((on_branch (old m) b).trans (h b))
  exact Prod.ext (e false) (e true)

theorem transfer (m : State) (t : W) : compress (install m t)=board m t := by
  rw [install,no_reread,realize]

theorem same_question (z : W) :
    pairSnd (compress z)=pairSnd z ∧
    (z∈source ↔ compress z∈language) ∧
    (compress z∈language ↔ (expand (compress z)).encode∈ThreeSAT.language) := by
  refine ⟨?_,Iff.rfl,(answer _).symm⟩
  rw [compress,board,pairSnd_pair]

theorem no_flip (z : W) :
    ¬(z∈source ∧ (expand (compress z)).encode∉ThreeSAT.language) ∧
    ¬(z∉source ∧ (expand (compress z)).encode∈ThreeSAT.language) :=
  ⟨fun h => h.2 ((end_to_end _).mp h.1),fun h => h.1 ((end_to_end _).mpr h.2)⟩

theorem neutral_iff (m : State) :
    asks (board m neutral) ↔ ∃ b, allow m b=true := by
  have e := parse m false [false] [true]
  have stateEq : state (board m neutral)=m := e.1
  have modeEq : mode (board m neutral)=false := e.2.1
  have sizeEq : size (board m neutral)=1 := e.2.2.1
  rw [local_iff modeEq,stateEq,sizeEq]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rintro i hi
  have eq : i=0 := by omega
  subst i
  obtain ⟨b,p⟩ := h
  refine ⟨b,p,?_⟩
  rw [show taskAt (board m neutral) 0=(false,true) from e.2.2.2 0]
  cases b <;> decide

theorem direction (x : W) : (∃ b, branch (pair x []) b) ↔ x∈ThreeSAT.language := by
  simp only [branch,pairFst_pair,pairSnd_pair,List.nil_append]
  rw [ThreeSAT.mem_language_iff_witness]
  constructor
  · rintro ⟨_,w,t,_⟩;exact ⟨w,t⟩
  · rintro ⟨w,t⟩
    cases w with
    | nil =>
      obtain ⟨⟨φ,e,_,sat⟩,syntaxOk⟩ := t
      have ex : CNF.eval [false] φ=true :=
        (CNF.eval_append_replicate_false [] 1 φ).trans sat
      exact ⟨false,[false],⟨⟨φ,e,by rw [List.length_singleton];omega,ex⟩,syntaxOk⟩,List.prefix_rfl⟩
    | cons b w => exact ⟨b,b::w,t,w,rfl⟩

theorem hard : ThreeSAT.language ≤ₚ source := by
  have f : embed∈FP := mem_FP_pair (mem_FP_pair id_mem_FP (constFn_mem_FP [])) (constFn_mem_FP _)
  refine ⟨_,f,fun x => ?_⟩
  change x∈ThreeSAT.language ↔ asks (compress (embed x))
  rw [embed,no_reread,neutral_iff,← direction x]
  exact exists_congr fun b => (on_branch _ _).symm

theorem complete_of (h : NPHard ThreeSAT.language) : NPComplete source :=
  ⟨source_np,fun _ n => (h _ n).trans hard⟩

theorem compression_iff (h : NPHard ThreeSAT.language) : compress∈FP ↔ P=NP := by
  refine ⟨fun fp => ?_,compress_fp⟩
  have r : source ≤ₚ language := ⟨_,fp,fun _ => Iff.rfl⟩
  exact h.P_eq_NP_of_mem_P (hard.mem_P (r.mem_P in_P))

/-- The same source CNF, the same addresses and the same two
enabled directions. Only the required quantifier differs. -/
theorem comparison :
    let jobs₄ := fun share => jobs share [false,false,true,true] [false,true,false,true]
    (install both (jobs₄ false)∈source ∧ install both (jobs₄ true)∉source) ∧
    (expand (compress (install both (jobs₄ false)))).encode∈ThreeSAT.language ∧
    (expand (compress (install both (jobs₄ true)))).encode∉ThreeSAT.language := by
  intro j
  have a : install both (j false)∈source := by
    change asks (compress _)
    rw [transfer];exact local_yes
  have b : install both (j true)∉source := by
    change ¬asks (compress _)
    rw [transfer];exact global_no
  exact ⟨⟨a,b⟩,(end_to_end _).mp a,mt (end_to_end _).mpr b⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.transfer
#print axioms Elevator.Middle.no_flip
#print axioms Elevator.Middle.hard
#print axioms Elevator.Middle.compression_iff
#print axioms Elevator.Middle.comparison
