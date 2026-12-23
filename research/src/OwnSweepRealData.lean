import OwnRealZero

/-! The two concrete REWIND controls share every field except the
last tape's deferred writable symbol. Neither is a halted control. -/
namespace CoastlineQ.Own.SweepReal
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open RealAuthor (Actions sourceMachine simulated action writes saved expected)
noncomputable section

variable {j : ℕ}

def instructions (n : ℕ) (sign : Bool) : Actions (n+1) :=
  if sign then RealAuthor.finalActions n else RealZero.finalActions n

def inner (B : TM j) (sign : Bool) : (packedPacketReplayTM (sourceMachine B)).Q :=
  SimQ.rewind ((packetReplayTM (sourceMachine B)).toNTM.qhalt,instructions (j+2) sign,
    (.blank,.right),.stay,.zero,.start,fun _ => false)

def ctrl (B : TM j) (sign : Bool) : (machine (sourceMachine B)).toTM.Q :=
  (MotionLift.replay (sourceMachine B)).f (inner B sign)

theorem ne (B : TM j) : ctrl B false ≠ ctrl B true := by
  intro e
  have eq := (MotionLift.replay (sourceMachine B)).inj e
  have pair := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq))
  have act : RealZero.finalActions (j+2)=RealAuthor.finalActions (j+2) :=
    congrArg (fun x => x.2.1) pair
  have last := congrFun act (Fin.last (j+2))
  simp [RealZero.finalActions,RealAuthor.finalActions] at last

theorem live (B : TM j) (sign : Bool) :
    ctrl B sign ≠ (machine (sourceMachine B)).toTM.qhalt :=
  MotionLift.replay_live _ _

variable {k : ℕ} {Q : Type}

/-- At the turnaround all fields from rewind are copied into SCATTER1.
This projection recovers exactly those seven fields from the result. -/
def undo : SimQ k Q → SimQ k Q
  | SimQ.scatter1 (q,f,g,d,a,b,_,rc,_,_,_) => SimQ.rewind (q,f,g,d,a,b,rc)
  | _ => SimQ.halt

/-- A different projection at the high slot, after the first triples
have been processed. Here only the six deferred fields are retained. -/
def unflag : SimQ k Q → SimQ k Q
  | SimQ.scatter1 (q,f,g,d,a,b,_,_,_,_,_) => SimQ.rewind (q,f,g,d,a,b,fun _ => false)
  | _ => SimQ.halt

def stored (N : NTM (j+1)) (c : Cfg (j+1) N.Q) : SimQ (j+1) N.Q :=
  SimQ.rewind ((action N c).1,writes N c,saved N c,(action N c).2.2.2.1,
    c.input.read,c.output.read,fun i => decide ((c.work i).read=Γ.start))

theorem stored_clear (N : NTM (j+1)) (c : Cfg (j+1) N.Q)
    (off : ∀ i, (c.work i).read≠Γ.start) :
    stored N c=unflag (expected N c) := by
  have e : (fun i => decide ((c.work i).read=Γ.start))=(fun _ => false) :=
    funext fun i => decide_eq_false (off i)
  rw [stored,e]
  rfl

end
end CoastlineQ.Own.SweepReal
#print axioms CoastlineQ.Own.SweepReal.ne
#print axioms CoastlineQ.Own.SweepReal.live
