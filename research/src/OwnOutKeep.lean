import OwnOutSpec
import OwnOutPrintData
import OwnLineageWalk

/-! A separate candidate for each physical output cell. The
mandatory current read, a tracked address and any alias must all
refer to the same old letter. The actual output write on the final
edge is deliberately outside this induction. -/
namespace CoastlineQ.Own.Output
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant OutControl
open NativeJoin (Old prior)
open scoped Classical
noncomputable section

variable {P : Packet} {F : Colors P.D.toTM} {A : BoolInv 2 P.D.toTM.Q}
    {r t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}

def fixed (P : Packet) (F : Colors P.D.toTM) (r : ℕ) :=
  OutPrint.condition F.ok F.seen r (P.cfg.output.cells r)

def sees (P : Packet) (F : Colors P.D.toTM) (r : ℕ) (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m a v, (∀ i, addressAtMost (2^P.w-1) (a i)) →
    (A t m a v=true ↔ fixed P F r (Stop.project P.w m) a v)

theorem read (s : sees P F r A) {u : Ink} (fit : NativeFits P.w t m a) :
    A t m a u=true ↔ fixed P F r m a u := by
  rw [s _ _ _ _ fit.2.2.2.2,Across.fixed fit]

theorem render {b : ℕ} (form : Early.Tests P.D P.w b (fun _ m a v => fixed P F r m a v)) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length≤b ∧ sees P F r (inv P C) := by
  obtain ⟨G,w,c,h⟩ := form
  obtain ⟨wf,e,val⟩ := Raw.render (width P.w) G (by unfold width;omega) w
  refine ⟨_,wf,e.trans_le c,fun t m a v small => ?_⟩
  have clip (i : ℕ) : Stop.clip P.w i<2^P.w := by
    rw [Stop.clip,Nat.fromBits_toBits_mod];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have fit : NativeFits P.w (Stop.clip P.w t) (Stop.project P.w m) a :=
    ⟨clip t,clip _,clip _,clip _,small⟩
  change Binary.observe _ (query P.D P.w t m a v)=true ↔ _
  rw [val _ (KnotRoundTrip.Next.Coast.Native.fixed _ _ _),←Stop.sameQuery P.D P.w t m a v]
  exact h _ _ _ _ fit

def move (P : Packet) (m : Meta P.D.toTM.Q) (v : Old) :=
  P.D.toTM.δ m.state (P.cfg.input.cells m.inputHead) (fun _ => v (.inr false)) (v (.inr true))

theorem letter {i : Fin 2} {s : ℕ} (loc : a i=Writable.out s)
    (sane : Consistent (extendAddr m a) v)
    (keep : (move P m v).2.2.1.toΓ = v (.inr true) ∨ v (.inr true)=Γ.start)
    (trueMark : s=m.outHead → v (.inr true)=Γ.start → s=0) :
    Staged.contents P m a v i=v (.inl i) := by
  rw [Staged.contents,loc,nextCell]
  split
  · rename_i edited
    have eq : v (.inl i)=v (.inr true) := sane _ _ (by simp [extendAddr,loc,edited.2])
    rw [eq]
    exact keep.resolve_right fun star => edited.1 (edited.2 ▸ trueMark edited.2 star)
  rfl

theorem preserves {z : Bits}
    (law : OutControl.Law P.D.toTM F) (mark : startOK P) (s : sees P F r A)
    (dec : decodeTrialBits (k:=2) P.w P.state z=some (.closure t m a v))
    (live : (Staged.after P m v).state≠P.D.toTM.qhalt)
    (act : Staged.active P t m a v) (old : prior A t m a v=true) :
    A (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true := by
  obtain ⟨fit,heads⟩ := Early.oldFits dec
  have seen := (read s heads).mp (NativeJoin.heads_available old)
  have data := (read s fit).mp (NativeJoin.prior_at old Sum.inl (fun _ _ p => p)
    ((distinctB_correct _).mp act.2.2.1))
  obtain ⟨valid,keeps,next⟩ := law m.state (P.cfg.input.cells m.inputHead)
    (v (.inr false)) (v (.inr true)) act.2.1 seen.1 (seen.2.1 1 rfl) live
  have sane := (consistentB_correct _ _).mp act.2.2.2
  apply (s _ _ _ _ fit.2.2.2.2).mpr
  refine ⟨valid,fun i slot => ?_,fun i slot => ?_⟩
  · apply next
    intro idle
    have same : (Stop.project P.w (Staged.after P m v)).outHead=m.outHead := by
      change Stop.clip P.w (moveIndex m.outHead (move P m v).2.2.2.2.2)=_
      change (move P m v).2.2.2.2.2=Dir3.stay at idle
      rw [idle,moveIndex,Stop.clip,Nat.fromBits_toBits fit.2.2.2.1]
    rw [same] at slot
    have ne : v (.inr true)≠Γ.start := by
      intro bad
      have forced := (P.D.toTM.δ_right_of_start m.state (P.cfg.input.cells m.inputHead)
        (fun _ => v (.inr false)) (v (.inr true))).2.2 bad
      rw [idle] at forced;contradiction
    rw [letter slot sane keeps (fun _ h => (ne h).elim)]
    exact sane _ _ (by simp [extendAddr,slot])
  have init := data.2.2 i slot
  apply (letter slot sane keeps _).trans init
  intro eq bad
  apply (mark (.out r)).mp
  have hit : v (.inl i)=v (.inr true) := sane _ _ (by simp [extendAddr,slot,eq])
  exact init.symm.trans (hit.trans bad)

theorem closed_out (law : OutControl.Law P.D.toTM F) (mark : startOK P)
    (beginning : F.ok P.cfg.state ∧ ∀ o, F.seen P.cfg.state o)
    (s : sees P F r A) : closed P A := by
  intro z good
  have inside := good.2
  unfold Stop.interior at inside
  rw [testTrialBits]
  cases d : decodeTrialBits (k:=2) P.w P.state z with
  | none => rfl
  | some q =>
    rw [d] at inside
    cases q with
    | forbid => exact inside.elim
    | initial a =>
      simp only [testTrial]
      split
      · apply (s _ _ _ _ (Stop.initialBound d)).mpr
        refine ⟨beginning.1,fun _ _ => beginning.2 _,fun i h => ?_⟩
        exact congrArg (viewCell P.cfg) h
      rfl
    | closure t m a v =>
      exact (Stop.transition _ _ _ _ _ _).mpr fun act old => preserves law mark s d inside act old
end
end CoastlineQ.Own.Output
#print axioms CoastlineQ.Own.Output.preserves
#print axioms CoastlineQ.Own.Output.closed_out
