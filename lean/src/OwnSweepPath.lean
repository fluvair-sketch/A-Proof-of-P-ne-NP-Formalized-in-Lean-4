import OwnSweepRealData
import OwnRealOutput
import OwnSweepWordData

/-! Real physical REWIND steps for either deferred sign. The work
contents are arbitrary beyond the portion swept. Reachability of
the chosen starting frame is a separate claim. -/
namespace CoastlineQ.Own.SweepPath
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (viewMeta)
open RealAuthor (sourceMachine)
open scoped Classical
noncomputable section

variable {j : ℕ} (B : TM j) (x : Qualified (sourceMachine B)) (sign : Bool)
    (g : ℕ → Γ)

def frame (u : ℕ) : Cfg 1 (machine (sourceMachine B)).toTM.Q :=
  let c := (packet (sourceMachine B) x).cfg
  ⟨SweepReal.ctrl B sign,c.input,fun _ => ⟨u,g⟩,{c.output with head:=1}⟩

theorem «meta» (u : ℕ) :
    viewMeta (frame B x sign g u)=Sweep.metaAt (sourceMachine B) (SweepReal.ctrl B sign) u := rfl

private theorem at_one (p : List Bool) (pos : 0<p.length) :
    (Tape.init (p.map Γ.ofBool)).cells 1=Γ.ofBool (p[0]?.getD false) := by
  cases p with
  | nil => exact (Nat.lt_irrefl _ pos).elim
  | cons _ _ => rfl

theorem read (u : ℕ) :
    (frame B x sign g u).output.read =
      Γ.ofBool (((family (sourceMachine B)).packet x)[0]?.getD false) :=
  by
    let p := (family (sourceMachine B)).packet x
    have eq : p.length=2*(Cylinder.desc (sourceMachine B)).length+2+
        (Shore.total (sourceMachine B) x.val).length := pair_length _ _
    have pos : 0<p.length := by rw [eq];omega
    have cells : (frame B x sign g u).output.cells=(Tape.init (p.map Γ.ofBool)).cells := rfl
    have head : (frame B x sign g u).output.head=1 := rfl
    rw [Tape.read,head,cells]
    exact at_one p pos

private theorem left {k : ℕ} (N : NTM k) (d : RewindData k N.Q) (i o : Tape)
    (hi : i.read≠Γ.start) (ho : o.read≠Γ.start) (u : ℕ) (free : g (u+1)≠Γ.start) :
    (NTM.singleTapeSim N).toTM.step ⟨.rewind d,i,fun _ => ⟨u+1,g⟩,o⟩=
      some ⟨.rewind d,i,fun _ => ⟨u,g⟩,o⟩ := by
  have keep : i.move (idleDir i.read)=i := transitionInput_eq_self hi
  have out := transitionTape_eq_self ho
  unfold transitionTape at out
  have back := writeAndMove_readBack (⟨u+1,g⟩ : Tape) free .left
  have off : (⟨u+1,g⟩ : Tape).read≠Γ.start := free
  have live : (SimQ.rewind d : SimQ k N.Q)≠.halt :=
    fun e => Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj e))
  simp only [TM.step,NTM.toTM,NTM.singleTapeSim,ite_eq_right live,simDelta,
    NTM.SingleTape.rewindStep,ite_eq_right off,keep,out,back]
  rfl

theorem step (u : ℕ) (free : g (u+1)≠Γ.start) :
    (machine (sourceMachine B)).toTM.step (frame B x sign g (u+1))=some (frame B x sign g u) := by
  let A := sourceMachine B
  let N := (packetReplayTM A).toNTM
  let d : RewindData (j+2+1) N.Q :=
    (N.qhalt,SweepReal.instructions (j+2) sign,(.blank,.right),.stay,.zero,.start,fun _ => false)
  let o := (frame B x sign g (u+1)).output
  have ho : o.read≠Γ.start := by
    unfold o
    rw [read]
    exact Γ.ofBool_ne_start _
  exact (MotionLift.replay A).step
    (left g N d (packet A x).cfg.input o (Enter.read A x) ho u free)

/-- A marker at the lower endpoint does not incur a turn: that
endpoint is reached but its outgoing transition is not taken. -/
theorem segment {v u : ℕ} (le : v≤u) (free : ∀ i, v < i → i≤u → g i≠Γ.start) :
    (machine (sourceMachine B)).toTM.reachesIn (u-v)
      (frame B x sign g u) (frame B x sign g v) := by
  induction u with
  | zero =>
    obtain rfl : v=0 := by omega
    exact .zero
  | succ u ih =>
    by_cases same : v=u+1
    · rw [same,Nat.sub_self]
      exact .zero
    have small : v≤u := by omega
    rw [show u+1-v=u-v+1 by omega]
    exact .step (step B x sign g u (free (u+1) (by omega) le_rfl))
      (ih small (fun i l r => free i l (by omega)))

theorem walk {H : ℕ} (marks : ∀ i≤H, g i=Γ.start ↔ i=0) {v u : ℕ} (le : v≤u) (top : u≤H) :
    (machine (sourceMachine B)).toTM.reachesIn (u-v)
      (frame B x sign g u) (frame B x sign g v) := by
  apply segment B x sign g le
  intro i above hi marker
  have e := (marks i (hi.trans top)).mp marker
  omega

private theorem immutable {M : TM 1} {c z : Cfg 1 M.Q} {t : ℕ} (r : M.reachesIn t c z) :
    z.input.cells=c.input.cells := by
  induction r with
  | zero => rfl
  | step s _ ih => exact ih.trans (Coast.Native.exactLocalStep s rfl).1

/-- If reachability and the metadata are independently supplied, the
only remaining free parameter of a real frame is its work contents. -/
theorem identify {t u : ℕ} {z : Cfg 1 (machine (sourceMachine B)).toTM.Q}
    (r : (machine (sourceMachine B)).toTM.reachesIn t (packet (sourceMachine B) x).cfg z)
    (head : viewMeta z=Sweep.metaAt (sourceMachine B) (SweepReal.ctrl B sign) u) :
    z=frame B x sign (z.work 0).cells u := by
  have state : z.state=SweepReal.ctrl B sign := congrArg Coast.Native.Meta.state head
  have live := fun e => SweepReal.live B sign (state.symm.trans e)
  have raw := RealOutput.raw (sourceMachine B) (Shore.suffix x.val) r live
  have input : z.input=(packet (sourceMachine B) x).cfg.input :=
    Tape.ext (congrArg Coast.Native.Meta.inputHead head) (immutable (M:=(machine (sourceMachine B)).toTM) r)
  refine Cfg.ext state input ?_
    (Tape.ext (congrArg Coast.Native.Meta.outHead head) raw)
  funext i
  rw [Subsingleton.elim i 0]
  exact Tape.ext (congrArg Coast.Native.Meta.workHead head) rfl

end
end CoastlineQ.Own.SweepPath
#print axioms CoastlineQ.Own.SweepPath.meta
#print axioms CoastlineQ.Own.SweepPath.read
#print axioms CoastlineQ.Own.SweepPath.step
#print axioms CoastlineQ.Own.SweepPath.walk
#print axioms CoastlineQ.Own.SweepPath.identify
