import OwnFlow

/-! A finite prediction for the real single-tape simulator.  In GATHER
the pending high code cell is observable only when a marked triple
is at its low cell.  Nothing else is discarded. -/
namespace CoastlineQ.Own.Predict
open Complexity Complexity.TM Complexity.NTM.SingleTape
open scoped Classical
noncomputable section

variable {k : ℕ} {Q : Type}

def color : SimQ k Q → SimQ k Q
  | SimQ.gather (q,acc,a,b,p,rf,z) =>
    SimQ.gather (q,acc,a,b,p,rf,if rf=true ∧ p.2=2 then z else Γ.blank)
  | s => s

theorem idem (s : SimQ k Q) : color (color s)=color s := by
  rcases s with _|⟨q,acc,a,b,p,rf,z⟩|_|_|_|_|⟨⟩
    <;> first | rfl | skip
  simp only [color]
  split_ifs <;> rfl

theorem stop (s : SimQ k Q) : color s=SimQ.halt ↔ s=SimQ.halt := by
  rcases s with _|⟨q,acc,a,b,p,rf,z⟩|_|_|_|_|⟨⟩
    <;> first | exact Iff.rfl | skip
  exact iff_of_false
    (fun h => Sum.inl_ne_inr (Sum.inr.inj h)) (fun h => Sum.inl_ne_inr (Sum.inr.inj h))

variable (N : NTM k)

def action (q : SimQ k N.Q) (i w o : Γ) :=
  (NTM.singleTapeSim N).toTM.δ q i (fun _ => w) o

def sample (q : SimQ k N.Q) := action N q Γ.zero Γ.zero Γ.zero

def direction (q : SimQ k N.Q) := (sample N q).2.2.2.2.1 0

def predictor : Motion.Model (NTM.singleTapeSim N).toTM where
  color := color
  predict q := color (sample N (color q)).1
  dir q := direction N (color q)

/-- The complete tuple of writes and directions is unchanged by
normalizing the state.  This holds even for sentinel reads. -/
theorem normalize (q : SimQ k N.Q) (i w o : Γ) :
    color (action N q i w o).1=color (action N (color q) i w o).1 ∧
      (action N q i w o).2=(action N (color q) i w o).2 := by
  rcases q with _|⟨q,acc,a,b,p,rf,z⟩|_|_|_|_|⟨⟩
    <;> first | exact ⟨rfl,rfl⟩ | skip
  by_cases blank : w=Γ.blank
  · simp [action,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep,color,blank]
  by_cases h : p.2=0
  · simp [action,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep,color,blank,h,advanceSweep]
  by_cases g : p.2=1
  · simp [action,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep,color,blank,g]
  have l : p.2=2 := by omega
  cases rf <;> simp [action,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep,color,blank,l]

theorem correct : Motion.Correct (predictor N) where
  halted := by
    intro q r e
    change color q=color r at e
    exact (stop q).symm.trans ((iff_of_eq (congrArg (· = SimQ.halt) e)).trans (stop r))
  same := by
    intro q r i w o e _
    change color q=color r at e
    obtain ⟨a,b⟩ := normalize N q i w o
    obtain ⟨u,v⟩ := normalize N r i w o
    rw [e] at a b
    exact ⟨a.trans u.symm,b.trans v.symm⟩

/-- A row with a specified normalized successor and a pure sweep
action. Its two writes retain the two old symbols away from markers. -/
def Row (q : SimQ k N.Q) (i w o : Γ) (r : SimQ k N.Q) (d : Dir3) :=
  let a := action N q i w o
  color a.1=r ∧ a.2=((fun _ => readBackWrite w),readBackWrite o,
    idleDir i,(fun _ => d),idleDir o)

variable {i w o : Γ} {s r : SimQ k N.Q} {d : Dir3}

theorem regular_of (hi : i≠Γ.start) (hw : w≠Γ.start) (ho : o≠Γ.start)
    (actual : Row N s i w o r d) (test : Row N s .zero .zero .zero r d)
    (next : direction N r=d) : Motion.regular (predictor N) s i w o := by
  obtain ⟨a,b⟩ := normalize N s .zero .zero .zero
  have guess : color (sample N (color (color s))).1=r := by
    rw [idem]
    exact a.symm.trans test.1
  have dir : direction N (color s)=d := by
    unfold direction sample
    rw [←b,test.2]
  obtain ⟨u,v⟩ := actual
  unfold action at u v
  dsimp only [Motion.regular,predictor]
  rw [u,v,guess,dir,next]
  exact ⟨hw,ho,rfl,rfl,by simp [idleDir,hi],rfl,by simp [idleDir,ho],
    toΓ_readBackWrite_of_ne_start hw,toΓ_readBackWrite_of_ne_start ho⟩

theorem binary {w : Γ} (h : w=Γ.zero ∨ w=Γ.one) : w≠Γ.start ∧ w≠Γ.blank := by
  rcases h with rfl|rfl <;> decide

theorem gather_dir (x : GatherData k N.Q) : direction N (SimQ.gather x)=Dir3.right := by
  obtain ⟨q,acc,a,b,p,rf,z⟩ := x
  change (gatherStep N false _ .zero .zero .zero).2.2.2.2.1 0=Dir3.right
  simp only [gatherStep,ite_eq_right (by decide : Γ.zero≠Γ.blank)]
  split
  · rfl
  split <;> rfl

variable {q : N.Q} {acc : Fin k → Γ} {a b z : Γ} {p : SweepPos k} {rf : Bool}

theorem gather_row (hw : w≠Γ.blank) (head : p.2=0 → w≠Γ.one) (off : rf=false) :
    Row N (SimQ.gather (q,acc,a,b,p,rf,z)) i w o
      (SimQ.gather (q,acc,a,b,advanceSweep k p,false,.blank)) .right := by
  subst rf
  by_cases h : p.2=0
  · simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep,hw,h,head h,color]
  by_cases g : p.2=1 <;>
    simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,gatherStep,hw,h,g,color]

theorem gather (hi : i≠Γ.start) (hw : w=Γ.zero ∨ w=Γ.one) (ho : o≠Γ.start)
    (head : p.2=0 → w≠Γ.one) (off : rf=false) :
    Motion.regular (predictor N) (SimQ.gather (q,acc,a,b,p,rf,z)) i w o :=
  regular_of N hi (binary hw).1 ho (gather_row N (binary hw).2 head off)
    (gather_row N (by decide) (fun _ => by decide) off) (gather_dir N _)

theorem rewind_row {x : RewindData k N.Q} (hw : w≠Γ.start) :
    Row N (SimQ.rewind x) i w o (SimQ.rewind x) .left := by
  obtain ⟨q,f,g,h,a,b,c⟩ := x
  simp [Row,action,NTM.toTM,NTM.singleTapeSim,simDelta,NTM.SingleTape.rewindStep,hw,color]
  rfl

theorem rewind {x : RewindData k N.Q} (hi : i≠Γ.start) (hw : w≠Γ.start) (ho : o≠Γ.start) :
    Motion.regular (predictor N) (SimQ.rewind x) i w o := by
  refine regular_of N hi hw ho (rewind_row N hw) (rewind_row N (by decide)) ?_
  unfold direction sample
  rw [(rewind_row N (x:=x) (i:=Γ.zero) (o:=Γ.zero) (w:=Γ.zero) (by decide)).2]

end
end CoastlineQ.Own.Predict
#print axioms CoastlineQ.Own.Predict.correct
#print axioms CoastlineQ.Own.Predict.gather
#print axioms CoastlineQ.Own.Predict.rewind
