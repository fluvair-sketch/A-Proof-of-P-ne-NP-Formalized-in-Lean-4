import OwnEnter
import Mathlib.Data.Nat.ModEq

/-! Finite control for the decision phase of the native compiler.
Only the residue of the physical WORK head is used for alignment.
One physical triple contains the head flag, then high and low bits. -/
namespace CoastlineQ.Own.Author
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open MotionLift (I)
noncomputable section

def block (j : ℕ) := 3*(j+1)
def position {k : ℕ} (s : SweepPos k) := 3*s.1.val+s.2.val+1
def aligned (j : ℕ) (s : SweepPos (j+1)) (r : ℕ) :=
  s.1.val < j+1 ∧ r=position s % block j
def highSlot (j : ℕ) : SweepPos (j+1) := (⟨j,by omega⟩,1)

variable {j : ℕ}

def recorded (N : NTM (j+1)) (q : N.Q) (f : Fin (j+1) → Γw × Dir3) :=
  (f (Fin.last j)).1=Γw.one → q=N.qhalt

def stage (N : NTM (j+1)) (r : ℕ) : SimQ (j+1) N.Q → Prop
  | SimQ.run _ => True
  | SimQ.gather d => d.1≠N.qhalt
  | SimQ.rewind d => recorded N d.1 d.2.1
  | SimQ.scatter1 (q,f,_,_,_,_,s,_,_,_,_) => recorded N q f ∧ aligned j s r
  | SimQ.scatter2 (_,_,_,_,_,s,_,_) => aligned j s r
  | SimQ.commit _ => True
  | SimQ.halt => True

def source (N : NTM (j+1)) (q : SimQ (j+1) N.Q) :=
  ∃ f g d a b rc lm mat,
    q = SimQ.scatter1 (N.qhalt,f,g,d,a,b,highSlot j,rc,lm,true,mat) ∧
      (f (Fin.last j)).1=Γw.one

def records (N : NTM (j+1)) := ∀ q i w o, q≠N.qhalt →
  (N.δ false q i w o).2.1 (Fin.last j)=Γw.one → (N.δ false q i w o).1=N.qhalt

variable (A : TM j)

def clean := ∀ q i w o, q≠A.qhalt → (A.δ q i w o).2.2.1=Γw.one → (A.δ q i w o).1=A.qhalt

def tail : I (packetDecisionTM A) (machine A).toTM :=
  let L := I.ofLift (Control.fused cleanupReplayTM (packetDecisionTM A))
  let B := L.comp (I.ofLift (Control.ordinary nativePacketPrepTM _))
  B.comp (I.ofLift (Control.dense (nativePackedCompilerTM A)))

theorem tail_halt : (tail A).f (packetDecisionTM A).qhalt = (machine A).toTM.qhalt :=
  (Control.dense (nativePackedCompilerTM A)).halt

def ok (q : (machine A).toTM.Q) (r : ℕ) : Prop :=
  ∃ s : (packetDecisionTM A).Q, (tail A).f s=q ∧
    Sum.elim (stage (packetReplayTM A).toNTM r) (fun _ => True) s

/-- The materialization flag is carried by the very same raw state. -/
def emits (q : (machine A).toTM.Q) : Prop :=
  ∃ f g d a b rc lm mat,
    q = (MotionLift.replay A).f
      (SimQ.scatter1 ((packetReplayTM A).toNTM.qhalt,f,g,d,a,b,highSlot j,rc,lm,true,mat)) ∧
    (f (Fin.last j)).1=Γw.one

theorem replay_ok {r : ℕ} {s : (packedPacketReplayTM A).Q}
    (h : stage (packetReplayTM A).toNTM r s) :
    ok A ((MotionLift.replay A).f s) r := ⟨Sum.inl s,rfl,h⟩

theorem record_clean (h : clean A) : records (packetReplayTM A).toNTM := by
  intro q i w o live marked
  apply h q o (fun n => w n.castSucc) (w (Fin.last j)) live
  simpa only [NTM.toTM,TM.toNTM,packetReplayTM,TM.retargetOutput,Fin.val_last,
    lt_self_iff_false,↓reduceDIte] using marked

end
end CoastlineQ.Own.Author
#print axioms CoastlineQ.Own.Author.record_clean
