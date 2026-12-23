import OwnFlow
import OwnMachine
import Complexitylib.Models.TuringMachine.SpaceTime.Internal.Reachability

/-! Transfer a motion model along a genuine component execution. The
component halt can be a live boundary of the larger machine. Counts
inspect the source of each step, while radii include both endpoints. -/
namespace CoastlineQ.Own.MotionLift
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open Motion (Model Correct frame)
open scoped Classical
noncomputable section

structure I (B M : TM 1) where
  f : B.Q → M.Q
  inj : Function.Injective f
  live : ∀ q, q≠B.qhalt → f q≠M.qhalt
  row : ∀ q i w o, q≠B.qhalt →
    let d := B.δ q i (fun _ => w) o
    M.δ (f q) i (fun _ => w) o = (f d.1,d.2)

namespace I
variable {B M N : TM 1}

def ofLift (L : Control.Lift B M) : I B M where
  f := L.f
  inj := L.inj
  live := fun _ h e => h (L.inj (e.trans L.halt.symm))
  row := L.row

/-- In particular the left halt is still a live state in this sequence. -/
def left (B M : TM 1) : I B (seqTM B M) where
  f := Sum.inl
  inj := fun _ _ => Sum.inl.inj
  live := fun _ _ => Sum.inl_ne_inr
  row := by
    intro q i w o go
    simp only [seqTM,ite_eq_right go]

variable (L : I B M)

def comp (K : I M N) : I B N where
  f q := K.f (L.f q)
  inj := K.inj.comp L.inj
  live := fun q h => K.live _ (L.live q h)
  row := by
    intro q i w o h
    dsimp only
    rw [K.row _ i w o (L.live _ h),L.row _ i w o h]

def embed (c : Cfg 1 B.Q) : Cfg 1 M.Q := ⟨L.f c.state,c.input,c.work,c.output⟩

theorem comp_embed (K : I M N) (c : Cfg 1 B.Q) :
    (L.comp K).embed c = K.embed (L.embed c) := rfl

private def extend {α : Type} (inside : B.Q → α) (outside : M.Q → α) (x : M.Q) : α :=
  if h : ∃ q, L.f q=x then inside h.choose else outside x

private theorem extend_at {α : Type} (a : B.Q → α) (b : M.Q → α) (q : B.Q) :
    L.extend a b (L.f q) = a q := by
  have e : ∃ r, L.f r=L.f q := ⟨q,rfl⟩
  rw [extend,dite_eq_left e,L.inj e.choose_spec]

def lift (F : Model B) : Model M where
  color := L.extend (fun q => L.f (F.color q)) id
  predict := L.extend (fun q => L.f (F.predict q)) id
  dir := L.extend F.dir (fun _ => Dir3.stay)

theorem color (F : Model B) (q : B.Q) : (L.lift F).color (L.f q) = L.f (F.color q) :=
  L.extend_at (fun r => L.f (F.color r)) id q

theorem predict (F : Model B) (q : B.Q) : (L.lift F).predict (L.f q) = L.f (F.predict q) :=
  L.extend_at (fun r => L.f (F.predict r)) id q

theorem dir (F : Model B) (q : B.Q) : (L.lift F).dir (L.f q) = F.dir q :=
  L.extend_at F.dir (fun _ => Dir3.stay) q

theorem outside (F : Model B) {x : M.Q} (miss : ¬∃ q, L.f q=x) :
    (L.lift F).color x=x ∧ (L.lift F).predict x=x ∧ (L.lift F).dir x=Dir3.stay := by
  simp only [lift,extend,dite_eq_right miss,id_eq,and_self]

/-- Distinct equally colored states must come from two active states
of the component. The singleton source halt is allowed at a splice. -/
theorem collision {F : Model B} (ok : Correct F) {x y : M.Q}
    (h : (L.lift F).color x=(L.lift F).color y) :
    x=y ∨ ∃ q r, L.f q=x ∧ L.f r=y ∧ F.color q=F.color r ∧ q≠B.qhalt ∧ r≠B.qhalt := by
  by_cases ux : ∃ q, L.f q=x
  · obtain ⟨q,rfl⟩ := ux
    rw [L.color] at h
    by_cases uy : ∃ r, L.f r=y
    · obtain ⟨r,rfl⟩ := uy
      rw [L.color] at h
      have eq := L.inj h
      have stops := ok.halted q r eq
      by_cases halt : q=B.qhalt
      · exact .inl (congrArg L.f (halt.trans (stops.mp halt).symm))
      exact .inr ⟨q,r,rfl,rfl,eq,halt,mt stops.mpr halt⟩
    rw [(L.outside F uy).1] at h
    exact (uy ⟨_,h⟩).elim
  rw [(L.outside F ux).1] at h
  by_cases uy : ∃ r, L.f r=y
  · obtain ⟨r,rfl⟩ := uy
    rw [L.color] at h
    exact (ux ⟨_,h.symm⟩).elim
  exact .inl (h.trans (L.outside F uy).1)

theorem correct {F : Model B} (ok : Correct F) : Correct (L.lift F) := by
  constructor
  · intro x y eq
    rcases L.collision ok eq with rfl|⟨q,r,rfl,rfl,_,a,b⟩
    · exact Iff.rfl
    · exact iff_of_false (L.live q a) (L.live r b)
  · intro x y i w o eq _
    rcases L.collision ok eq with rfl|⟨q,r,rfl,rfl,h,a,b⟩
    · exact ⟨rfl,rfl⟩
    · obtain ⟨same,rest⟩ := ok.same q r i w o h a
      dsimp only
      rw [L.row _ i w o a,L.row _ i w o b]
      exact ⟨(L.color F _).trans ((congrArg L.f same).trans (L.color F _).symm),rest⟩

theorem regular (F : Model B) {q : B.Q} (go : q≠B.qhalt) (i w o : Γ) :
    Motion.regular (L.lift F) (L.f q) i w o ↔ Motion.regular F q i w o := by
  simp only [Motion.regular,L.row q i w o go,L.color,L.predict,L.dir,L.inj.eq_iff]

theorem calm (F : Model B) {c : Cfg 1 B.Q} (go : c.state≠B.qhalt) :
    Motion.calm (L.lift F) (L.embed c) ↔ Motion.calm F c := L.regular F go _ _ _

variable {c d : Cfg 1 B.Q} {n s : ℕ}

theorem step (h : B.step c=some d) : M.step (L.embed c)=some (L.embed d) := by
  have go := B.state_ne_qhalt_of_step h
  have live := L.live _ go
  have row := L.row c.state c.input.read (c.work 0).read c.output.read go
  have single : (fun _ : Fin 1 => (c.work 0).read)=(fun i => (c.work i).read) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [single] at row
  rw [TM.step,ite_eq_right go] at h
  rw [←Option.some.inj h]
  simp only [TM.step,embed,ite_eq_right live,row]

theorem transport (path : B.reachesIn n c d) : M.reachesIn n (L.embed c) (L.embed d) := by
  induction path with
  | zero => exact .zero
  | step h _ ih => exact .step (L.step h) ih

theorem frames (path : B.reachesIn n c d) (le : s≤n) :
    frame M (L.embed c) s = L.embed (frame B c s) := by
  obtain ⟨u,p,_⟩ := TM.reachesIn_prefix_internal path le
  rw [show frame B c s=u from Elevator.Third.sim _ p]
  exact Elevator.Third.sim _ (L.transport p)

private theorem active (path : B.reachesIn n c d) (lt : s<n) :
    (frame B c s).state≠B.qhalt := by
  obtain ⟨u,p,k⟩ := TM.reachesIn_prefix_internal path lt.le
  rw [show n-s = (n-s-1)+1 by omega] at k
  obtain ⟨_,h,_⟩ := TM.reachesIn_succ_iff.mp k
  rw [show frame B c s=u from Elevator.Third.sim _ p]
  exact B.state_ne_qhalt_of_step h

theorem exceptions (F : Model B) (path : B.reachesIn n c d) :
    ((Finset.range n).filter fun s => ¬Motion.calm (L.lift F) (frame M (L.embed c) s)) =
      ((Finset.range n).filter fun s => ¬Motion.calm F (frame B c s)) := by
  ext s
  rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_range]
  by_cases lt : s<n
  · rw [L.frames path lt.le,L.calm F (active path lt)]
  · simp [lt]

theorem changes (F : Model B) (path : B.reachesIn n c d) :
    Motion.changes (L.lift F) (L.embed c) n = Motion.changes F c n :=
  congrArg Finset.card (L.exceptions F path)

theorem radius (path : B.reachesIn n c d) (R : ℕ) :
    Motion.radius M (L.embed c) n R ↔ Motion.radius B c n R := by
  unfold Motion.radius
  apply forall_congr'
  intro j
  by_cases le : j≤n
  · rw [L.frames path le]
    rfl
  · simp [le]

end I

variable {j : ℕ} (A : TM j)

/-- Left-hand replay in the decision machine, then the two right-hand
inclusions, then the original dense control numbering. -/
def replay : I (packedPacketReplayTM A) (machine A).toTM :=
  let decision : I (packedPacketReplayTM A) (packetDecisionTM A) :=
    I.left (packedPacketReplayTM A) (writePackedVerdictTM j)
  let tail := decision.comp (I.ofLift (Control.fused cleanupReplayTM (packetDecisionTM A)))
  let native := tail.comp (I.ofLift (Control.ordinary nativePacketPrepTM _))
  native.comp (I.ofLift (Control.dense (nativePackedCompilerTM A)))

theorem replay_embed (c : Cfg 1 (packedPacketReplayTM A).Q) :
    (replay A).embed c =
      (nativePackedCompilerTM A).descCfg
        ⟨Sum.inr (Sum.inr (Sum.inl c.state)),c.input,c.work,c.output⟩ := rfl

/-- Even the final frame of replay is before the compiler's halt. -/
theorem replay_live (q : (packedPacketReplayTM A).Q) :
    (replay A).f q ≠ (machine A).toTM.qhalt := by
  apply (I.ofLift (Control.dense (nativePackedCompilerTM A))).live
    (Sum.inr (Sum.inr (Sum.inl q)))
  apply (I.ofLift (Control.ordinary nativePacketPrepTM
    (fusedSeqTM cleanupReplayTM (packetDecisionTM A)))).live (Sum.inr (Sum.inl q))
  apply (I.ofLift (Control.fused cleanupReplayTM (packetDecisionTM A))).live (Sum.inl q)
  exact Sum.inl_ne_inr

theorem replay_correct {F : Model (packedPacketReplayTM A)} (ok : Correct F) :
    Correct ((replay A).lift F) := (replay A).correct ok

end
end CoastlineQ.Own.MotionLift
#print axioms CoastlineQ.Own.MotionLift.I.correct
#print axioms CoastlineQ.Own.MotionLift.I.regular
#print axioms CoastlineQ.Own.MotionLift.I.transport
#print axioms CoastlineQ.Own.MotionLift.I.changes
#print axioms CoastlineQ.Own.MotionLift.I.radius
#print axioms CoastlineQ.Own.MotionLift.replay_live
#print axioms CoastlineQ.Own.MotionLift.replay_correct
