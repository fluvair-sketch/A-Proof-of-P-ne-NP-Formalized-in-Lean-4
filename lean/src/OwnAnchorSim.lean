import OwnAnchor

/-! The scattered work head must have returned to its marker
before COMMIT. This is a property of the whole transition table.
It does not use correctness of a simulated input or a time bound. -/
namespace CoastlineQ.Own.Anchor
open Complexity Complexity.TM
open Complexity.NTM.SingleTape
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

variable {k : ℕ} (N : NTM k)

def sim : SimQ k N.Q → Option ℕ
  | SimQ.run _ => some 1
  | SimQ.commit _ => some 1
  | SimQ.halt => some 1
  | _ => none

theorem run_bound (q : N.Q) (i w o : Γ) {p : ℕ} (ok : p=0 ∨ p=1)
    (mark : w=Γ.start ↔ p=0) :
    shift (NTM.singleTapeSim N).toTM (sim N) (SimQ.run q) i w o p := by
  simp only [shift,NTM.toTM,NTM.singleTapeSim,simDelta]
  split
  · change moveIndex p (idleDir w)=1
    rw [idle mark];split <;> omega
  · trivial

theorem sim_ok : sound (NTM.singleTapeSim N).toTM (sim N) := by
  intro x i w o p live old mark
  rcases x with q | d | d | d | d | d | ⟨⟩
  · exact run_bound N q i w o (.inr old) mark
  · change shift (NTM.singleTapeSim N).toTM (sim N) (SimQ.gather d) i w o p
    simp only [shift,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep]
    (repeat' split) <;> trivial
  · change shift (NTM.singleTapeSim N).toTM (sim N) (SimQ.rewind d) i w o p
    simp only [shift,NTM.toTM,NTM.singleTapeSim,simDelta,NTM.SingleTape.rewindStep]
    split <;> trivial
  · change shift (NTM.singleTapeSim N).toTM (sim N) (SimQ.scatter1 d) i w o p
    simp only [shift,NTM.toTM,NTM.singleTapeSim,simDelta]
    rcases scatter1Step_fst_eq_scatter1_or_scatter2 d i w o with ⟨s,h⟩|⟨s,h⟩ <;>
      rw [h] <;> trivial
  · change shift (NTM.singleTapeSim N).toTM (sim N) (SimQ.scatter2 d) i w o p
    simp only [shift,NTM.toTM,NTM.singleTapeSim,simDelta,scatter2Step]
    by_cases zero : w=Γ.start
    · rw [ite_eq_left zero,ite_eq_left zero,mark.mp zero]
      exact (rfl : (1:ℕ)=1)
    simp only [ite_eq_right zero]
    (repeat' split) <;> trivial
  · change shift (NTM.singleTapeSim N).toTM (sim N) (SimQ.commit d) i w o p
    change p=1 at old
    change moveIndex p (idleDir w)=1
    rw [idle mark];split <;> omega
  exact (live rfl).elim

variable {j : ℕ} (A : TM j)

def replay : Map (packedPacketReplayTM A) := sim (packetReplayTM A).toNTM

def decision : Map (packetDecisionTM A) :=
  seq (M:=packedPacketReplayTM A) (B:=writePackedVerdictTM j) (replay A) (verdict j)

theorem decision_ok : sound (packetDecisionTM A) (decision A) := by
  apply ordinary (M:=packedPacketReplayTM A) (B:=writePackedVerdictTM j) _ _
    (sim_ok (packetReplayTM A).toNTM) (verdict_ok j)
  intro p h
  change p=1 at h
  rw [h]
  exact (rfl : (1:ℕ)=1)

def tail : Map (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) :=
  fuse (M:=cleanupReplayTM) (B:=packetDecisionTM A) clean (decision A)

theorem tail_ok : sound (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) (tail A) := by
  apply fused clean (decision A) clean_ok (decision_ok A)
  intro i w o p h mark
  change p=0 at h
  have keep := run_bound (packetReplayTM A).toNTM (packetReplayTM A).toNTM.qstart
    i w o (.inl h) mark
  have ne : (packedPacketReplayTM A).qstart≠(packedPacketReplayTM A).qhalt :=
    Sum.inl_ne_inr
  simp only [shift,packetDecisionTM,seqTM,ite_eq_right ne]
  exact keep

def table : Map (nativePackedCompilerTM A) :=
  seq (M:=nativePacketPrepTM) (B:=fusedSeqTM cleanupReplayTM (packetDecisionTM A))
    (fun _ => none) (tail A)

theorem table_ok : sound (nativePackedCompilerTM A) (table A) := by
  apply ordinary (M:=nativePacketPrepTM) (B:=fusedSeqTM cleanupReplayTM (packetDecisionTM A))
    (fun _ => none) (tail A) (fun _ _ _ _ _ _ _ _ => trivial) (tail_ok A)
  intro p _
  trivial

theorem target : table A (Control.native A).readHi=some (verdictAddr j) := by
  change some (verdictAddr j-0)=_
  rw [Nat.sub_zero]

end
end CoastlineQ.Own.Anchor
#print axioms CoastlineQ.Own.Anchor.sim_ok
#print axioms CoastlineQ.Own.Anchor.table_ok
#print axioms CoastlineQ.Own.Anchor.target
