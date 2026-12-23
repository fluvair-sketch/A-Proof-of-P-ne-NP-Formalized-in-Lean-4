import OwnMenuClock
import OwnRealOutput

/-! Both orders of the actual head pair. The control alone ensures
that this is an effective ONE command on an old ZERO, even off a run. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits viewMeta viewCell addressAtMost)
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) {q : (machine A).toTM.Q}

theorem live (h : Author.emits A q) : q≠(machine A).toTM.qhalt := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_⟩ := h
  exact MotionLift.replay_live A _

theorem δ_one (h : Author.emits A q) (i o : Γ) :
    let a := (machine A).toTM.δ q i (fun _ => Γ.zero) o
    a.2.1 0=Γw.one ∧ a.1≠(machine A).toTM.qhalt := by
  obtain ⟨f,g,d,a,b,rc,lm,mat,rfl,one⟩ := h
  let N := (packetReplayTM A).toNTM
  let s := SimQ.scatter1 (N.qhalt,f,g,d,a,b,Author.highSlot j,rc,lm,true,mat)
  have go : s≠(packedPacketReplayTM A).qhalt := by
    change s≠SimQ.halt
    simp [s,SimQ.scatter1,SimQ.halt]
  dsimp only
  rw [(MotionLift.replay A).row s i Γ.zero o go]
  refine ⟨?_,MotionLift.replay_live A _⟩
  have last : (f (⟨j,Nat.lt_succ_self j⟩ : Fin (j+1))).1=Γw.one := one
  change ((NTM.singleTapeSim N).toTM.δ s i (fun _ => Γ.zero) o).2.1 0=Γw.one
  simp [NTM.toTM,NTM.singleTapeSim,s,simDelta,scatter1Step,Author.highSlot,last,encSymW]

theorem distinct (j : ℕ) (dir : Bool) : Function.Injective (addr j dir) := by
  intro i k e
  cases dir <;> fin_cases i <;> fin_cases k <;> first | rfl | cases e

theorem bounded {w : ℕ} (h : 3*j+3<2^w) (dir : Bool) (i : Fin 2) :
    addressAtMost (2^w-1) (addr j dir i) := by
  have wk : verdictAddr j≤2^w-1 := by unfold verdictAddr; omega
  have out : 1≤2^w-1 := by omega
  cases dir <;> fin_cases i <;> first | exact wk | exact out

variable (d : ℕ) {t s : ℕ} {z : Cfg 1 (machine A).toTM.Q}

theorem frame (p : (machine A).toTM.reachesIn s (Finish.checkpoint A d) z)
    (e : RealAuthor.Event A z) (state : z.state=q) :
    viewMeta z=metaAt A q ∧
      ∀ dir, (fun i => viewCell z (addr j dir i))=ink (Shore.page A d) dir := by
  have out := RealOutput.author A d p e
  obtain ⟨_,head,inp,op,zero,_⟩ := e
  rw [Tape.read,op] at out
  rw [Tape.read,head] at zero
  refine ⟨by rw [viewMeta,state,head,inp,op];rfl,?_⟩
  intro dir
  funext i
  cases dir <;> fin_cases i <;> first | exact zero | exact out

def key (d s : ℕ) (q : (machine A).toTM.Q) (dir : Bool) :=
  Coast.Native.query (machine A) (Shore.span A d) s (metaAt A q)
    (addr j dir) (ink (Shore.page A d) dir)

theorem present {C : RawCircuit} (label : Contest.Printed A d t)
    (p : (machine A).toTM.reachesIn s (Finish.checkpoint A d) z)
    (e : RealAuthor.Event A z) (state : z.state=q)
    (pass : Contest.passes (Shore.page A d) C.encode)
    (low : s≤Contest.last A d t) (dir : Bool) :
    Binary.observe C (key A d s q dir)=true := by
  obtain ⟨m,b⟩ := frame A d p e state
  have fit : 3*j+3<2^Shore.span A d := label.fit.2.2.2.1
  have seen := Select.terminal A d pass p (low.trans label.room)
    _ (distinct j dir) (bounded fit dir)
  erw [m,b dir] at seen
  exact seen

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.δ_one
#print axioms CoastlineQ.Own.Menu.present
