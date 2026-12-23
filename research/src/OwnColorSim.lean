import OwnColor
import OwnReset

/-! The deferred direction for the read-only input is always
idle. A deferred transition to the simulated halt has to have seen
the mark of the *physical output* (the short machine's input). -/
namespace CoastlineQ.Own.Park
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {k : ℕ} (N : NTM k)

def stored (q : N.Q) (di : Dir3) (i o : Γ) :=
  di=idleDir i ∧ (q=N.qhalt → o=Γ.start)

def accepts : SimQ k N.Q → Prop
  | SimQ.run _ => True
  | SimQ.gather d => d.1≠N.qhalt
  | SimQ.rewind d => stored N d.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1
  | SimQ.scatter1 d => stored N d.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1
  | SimQ.scatter2 d => stored N d.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1
  | SimQ.commit d => stored N d.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2
  | SimQ.halt => True

def need : SimQ k N.Q → Prop
  | SimQ.run q => q=N.qhalt
  | SimQ.gather d => d.2.2.2.1=Γ.start
  | SimQ.rewind d => d.2.2.2.2.2.1=Γ.start
  | SimQ.scatter1 d => d.2.2.2.2.2.1=Γ.start
  | SimQ.scatter2 d => d.2.2.2.2.1=Γ.start
  | SimQ.commit d => d.2.2.2.2.2=Γ.start
  | SimQ.halt => True

def packed : Color (SimQ k N.Q) := ⟨accepts N,need N⟩

def records := ∀ q i w o, q≠N.qhalt →
  let d := N.δ false q i w o
  stored N d.1 d.2.2.2.1 i o

theorem input_ok (i s : Γ) :
    (if s=Γ.start then idleDir i else safeDir i (idleDir s))=idleDir i := by
  cases i <;> cases s <;> rfl

theorem packed_ok (norm : records N) :
    legal (NTM.singleTapeSim N).toTM (packed N) := by
  intro x i w o live ok
  rcases x with q | d | d | d | d | d | ⟨⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.run q) i w o
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta]
    split
    · rename_i h
      exact ⟨trivial,rfl,fun _ => ⟨rfl,Or.inr h⟩⟩
    · rename_i h
      exact ⟨h,rfl,fun s => ⟨rfl,Or.inl s⟩⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.gather d) i w o
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep]
    split
    · exact ⟨norm _ _ _ _ ok,keep⟩
    split
    · exact ⟨ok,keep⟩
    split <;> exact ⟨ok,keep⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.rewind d) i w o
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,NTM.SingleTape.rewindStep]
    split <;> exact ⟨ok,keep⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.scatter1 d) i w o
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,scatter1Step]
    (repeat' split) <;> exact ⟨ok,keep⟩
  · change Step (NTM.singleTapeSim N).toTM (packed N) (SimQ.scatter2 d) i w o
    simp only [Step,NTM.toTM,NTM.singleTapeSim,simDelta,scatter2Step]
    (repeat' split) <;> exact ⟨ok,keep⟩
  · obtain ⟨q,c,e,di,s,t⟩ := d
    change stored N q di s t at ok
    refine ⟨trivial,?_,?_⟩
    · change (if s=Γ.start then idleDir i else safeDir i di)=idleDir i
      rw [ok.1,input_ok]
    intro halt
    have seen : t=Γ.start := ok.2 halt
    refine ⟨?_,Or.inr seen⟩
    change (if t=Γ.start then idleDir o else safeDir o e)=idleDir o
    rw [ite_eq_left seen]
  exact (live rfl).elim

variable {j : ℕ} (A : TM j)

def replay : Color (packedPacketReplayTM A).Q := packed (packetReplayTM A).toNTM
def decision : Color (packetDecisionTM A).Q := join (replay A) (write j)
def tail : Color (fusedSeqTM cleanupReplayTM (packetDecisionTM A)).Q := join clean (decision A)
def native : Color (nativePackedCompilerTM A).Q := join prep (tail A)

theorem replay_ok (norm : Reset.marked A) : legal (packedPacketReplayTM A) (replay A) := by
  apply packed_ok
  intro q i w o live
  exact ⟨rfl,norm.2 q o (fun r => w r.castSucc) (w (Fin.last j)) live⟩

theorem decision_ok (norm : Reset.marked A) : legal (packetDecisionTM A) (decision A) :=
  ordinary _ _ (replay_ok A norm) (write_ok j) trivial (fun _ => trivial)

theorem tail_ok (norm : Reset.marked A) :
    legal (fusedSeqTM cleanupReplayTM (packetDecisionTM A)) (tail A) :=
  fused _ _ clean_ok (decision_ok A norm) trivial (fun h => (norm.1 h).elim) Sum.inl_ne_inr

theorem native_ok (norm : Reset.marked A) : legal (nativePackedCompilerTM A) (native A) :=
  ordinary (M:=nativePacketPrepTM) prep (tail A) (fun _ _ _ _ l h => (l h).elim)
    (tail_ok A norm) trivial False.elim

end
end CoastlineQ.Own.Park
#print axioms CoastlineQ.Own.Park.packed_ok
#print axioms CoastlineQ.Own.Park.native_ok
