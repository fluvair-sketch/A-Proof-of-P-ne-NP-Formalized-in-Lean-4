import VLCrossBoard
import VLSingleCode

/-!
The required response rank already occurs for a single genuine fixed
component, unconditionally. On these legal inputs, comparing the two
visible words realizes the equality matrix. Hence low response rank
on this particular family cannot hold for the full inventory.
-/
namespace VerifierLift.Cross
noncomputable section
open scoped Classical
open PNP.TriangleSimulation Complexity BarrierRoundTrip
open DefectTensor (Axis)
open LivePairs (Query view)

def equality : Language := {w | pairFst w=pairSnd w}

theorem equality_P : equality∈P :=
  FPPred.mem_P (Board.eq_fp pairFst_mem_FP pairSnd_mem_FP)

theorem separator :
    ∃ c : Probe, 0<c.degree ∧
      ∀ n, (∀ s t : Axis n, c.answer (tape n s t) = if s=t then 1 else 0) ∧
      mask (segment (tape n) c)=1 ∧ channel (tape n) c=2^n := by
  obtain ⟨c,p,law⟩ := Single.engine equality_P
  refine ⟨c,p,fun n => ?_⟩
  have eq (s t : Axis n) : c.answer (tape n s t)=if s=t then 1 else 0 := by
    have same : Public.source true s=Public.source true t ↔ s=t :=
      ⟨recover,fun e => congrArg (Public.source true) e⟩
    rw [law]
    simp only [tape,equality,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,same]
  have full : mask (segment (tape n) c)=1 := by
    ext i j
    by_cases h : i=j <;> simp [mask,segment,eq,h,Matrix.one_apply]
  exact ⟨eq,full,by rw [channel,full,Matrix.rank_one,card]⟩

theorem full :
    ∃ k₀, ∀ k≥k₀, ∀ n, mixed (inventory k) n=∅ ∧
      (mask (report (inventory k) (tape n))).rank=2^n ∧ 2^n≤cost (inventory k) (tape n) := by
  obtain ⟨c,p,ok⟩ := separator
  refine ⟨max c.degree c.size,fun k lo n => ?_⟩
  have pos : 0<c.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (c.table.seed 0).isLt
  have mem : c∈inventory k := mem_inventory.mpr
    ⟨⟨p,(Nat.le_max_left _ _).trans lo⟩,pos,(Nat.le_max_right _ _).trans lo⟩
  obtain ⟨pick,g⟩ := signature_component mem
  have test (a b : Axis n) : report (inventory k) (tape n) a b=
      report (inventory k) (tape n) a a ↔ a=b := by
    constructor
    · intro e
      have h : c.answer (tape n a b)=c.answer (tape n a a) :=
        (g _).symm.trans ((congrArg pick e).trans (g _))
      by_contra ne
      rw [(ok n).1,(ok n).1,ite_eq_right ne,ite_eq_left rfl] at h
      contradiction
    · rintro rfl;rfl
  have empty : mixed (inventory k) n=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z m
    obtain ⟨e,r⟩ := (same _ _).mp m
    exact r ((test _ _).mp e).symm
  have unit : mask (report (inventory k) (tape n))=1 := by
    ext i j
    simp [mask,test,Matrix.one_apply]
  have exactRank : (mask (report (inventory k) (tape n))).rank=2^n :=
    by rw [unit,Matrix.rank_one,card]
  exact ⟨empty,exactRank,exactRank.ge.trans (simultaneous _ _)⟩

end
end VerifierLift.Cross
