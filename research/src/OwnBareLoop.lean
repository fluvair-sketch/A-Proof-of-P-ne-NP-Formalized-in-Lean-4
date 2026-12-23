import OwnBareLoopData
import OwnMachine

/-! A finite invariant for the compiled looping source. Every
transition is checked on arbitrary read symbols. No source run,
time bound, qualification or restriction to reachable tapes enters
the proof. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

structure Shield (M : TM 1) where
  ok : M.Q → Prop
  start : ok M.qstart
  stop : ¬ok M.qhalt
  step : ∀ q i w o, ok q → ok (M.δ q i (fun _ => w) o).1

namespace Shield
variable {M B : TM 1}

/-- Once the left component is shielded, no state on the right
is ever required. In this application the right side is the writer. -/
def left (F : Shield M) (B : TM 1) : Shield (seqTM M B) where
  ok := Sum.elim F.ok (fun _ => False)
  start := F.start
  stop := id
  step := by
    rintro (q|q) i w o h
    · have go : q≠M.qhalt := fun e => F.stop (e ▸ (show F.ok q from h))
      simp only [seqTM,ite_eq_right go]
      exact F.step _ i w o h
    exact False.elim h

/-- All states of an arbitrary preprocessing phase are permitted. -/
def ordinary (M : TM 1) (F : Shield B) : Shield (seqTM M B) where
  ok := Sum.elim (fun _ => True) F.ok
  start := trivial
  stop := F.stop
  step := by
    rintro (q|q) i w o h
    · simp only [seqTM]
      split
      · exact F.start
      trivial
    have go : q≠B.qhalt := fun e => F.stop (e ▸ (show F.ok q from h))
    simp only [seqTM,ite_eq_right go]
    exact F.step _ i w o h

/-- The fused splice executes the first right-hand transition on
the same counterfactual symbols instead of merely entering qstart. -/
def fused (M : TM 1) (F : Shield B) : Shield (fusedSeqTM M B) where
  ok := Sum.elim (fun _ => True) F.ok
  start := trivial
  stop := F.stop
  step := by
    rintro (q|q) i w o h
    · simp only [fusedSeqTM]
      split
      · exact F.step _ i w o F.start
      trivial
    exact F.step _ i w o h

end Shield

variable {k : ℕ} (N : NTM k)

def carries : SimQ k N.Q → Prop
  | SimQ.run q => q≠N.qhalt
  | SimQ.gather d => d.1≠N.qhalt
  | SimQ.rewind d => d.1≠N.qhalt
  | SimQ.scatter1 d => d.1≠N.qhalt
  | SimQ.scatter2 d => d.1≠N.qhalt
  | SimQ.commit d => d.1≠N.qhalt
  | SimQ.halt => False

def simulation (start : N.qstart≠N.qhalt)
    (openStep : ∀ q i w o, q≠N.qhalt → (N.δ false q i w o).1≠N.qhalt) :
    Shield (NTM.singleTapeSim N).toTM where
  ok := carries N
  start := start
  stop := id
  step := by
    intro x i w o ok
    change carries N (simDelta N false x i (fun _ => w) o).1
    rcases x with q|d|d|d|d|d|⟨⟩
    · change q≠N.qhalt at ok
      simp only [simDelta,ite_eq_right ok]
      exact ok
    · change d.1≠N.qhalt at ok
      simp only [simDelta,gatherStep]
      split
      · exact openStep _ _ _ _ ok
      split
      · exact ok
      split <;> exact ok
    · simp only [simDelta,NTM.SingleTape.rewindStep]
      split <;> exact ok
    · simp only [simDelta,scatter1Step]
      (repeat' split) <;> exact ok
    · simp only [simDelta,scatter2Step]
      (repeat' split) <;> exact ok
    · exact ok
    exact False.elim ok

variable {j : ℕ} (A : TM j)

def unrestricted :=
  A.qstart≠A.qhalt ∧ ∀ q i w o, q≠A.qhalt → (A.δ q i w o).1≠A.qhalt

def replay (h : unrestricted A) : Shield (packedPacketReplayTM A) :=
  simulation (packetReplayTM A).toNTM h.1
    (fun q _ w o go => h.2 q o (fun r => w r.castSucc) (w (Fin.last j)) go)

def native (h : unrestricted A) : Shield (nativePackedCompilerTM A) :=
  Shield.ordinary nativePacketPrepTM (Shield.fused cleanupReplayTM
    ((replay A h).left (writePackedVerdictTM j)))

def image (M : TM 1) (F : Shield M) (s : M.descOfTM.toTM.Q) :=
  ∃ q, Control.code M q=s ∧ F.ok q

theorem dense (M : TM 1) (F : Shield M) :
    ¬image M F M.descOfTM.toTM.qhalt ∧
    ∀ q i w o, image M F q → image M F (M.descOfTM.toTM.δ q i (fun _ => w) o).1 := by
  constructor
  · rintro ⟨q,e,h⟩
    have eq : q=M.qhalt := (Control.dense M).inj (e.trans (Control.dense M).halt.symm)
    exact F.stop (eq ▸ h)
  rintro _ i w o ⟨q,rfl,h⟩
  rw [Control.query]
  exact ⟨_,rfl,F.step q i w o h⟩

theorem protect (h : unrestricted A) :
    ∃ ok : (machine A).toTM.Q → Prop,
      (∀ pad : ℕ, ok (Select.packet A pad).cfg.state) ∧
      ¬ok (machine A).toTM.qhalt ∧
      ∀ q i w o, ok q → ok ((machine A).toTM.δ q i (fun _ => w) o).1 := by
  refine ⟨image (nativePackedCompilerTM A) (native A h),?_,dense _ (native A h)⟩
  intro pad
  exact ⟨(nativeCompilerCheckpoint A (machine A) (Shore.suffix pad)).state,rfl,trivial⟩

theorem protection :
    ∃ ok : (machine loop).toTM.Q → Prop,
      (∀ pad : ℕ, ok (Select.packet loop pad).cfg.state) ∧
      ¬ok (machine loop).toTM.qhalt ∧
      ∀ q i w o, ok q → ok ((machine loop).toTM.δ q i (fun _ => w) o).1 :=
  protect loop ⟨active,fun q i w o _ => next q i w o⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.simulation
#print axioms CoastlineQ.Own.Bare.protect
#print axioms CoastlineQ.Own.Bare.protection
