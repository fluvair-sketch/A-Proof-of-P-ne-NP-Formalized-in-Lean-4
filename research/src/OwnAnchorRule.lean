import OwnAcross
import OwnAnchorSim

/-! The head table on the real compiler as an original native filter. -/
namespace CoastlineQ.Own.Anchor
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native
open PNPBlueprint.FixedAlternation
open Quant
open scoped Classical
noncomputable section

variable (M : TM 1)
def push (f : Map M) : Map M.descOfTM.toTM :=
  Function.extend (Control.code M) f (fun _ => none)

theorem back (f : Map M) (q : M.Q) : push M f (Control.code M q)=f q :=
  (Control.dense M).inj.extend_apply f _ q

theorem cast_step (f : Map M) (h : sound M f) (q : M.Q) (i w o : Γ) (p : ℕ)
    (live : Control.code M q≠M.descOfTM.toTM.qhalt)
    (old : atCell (push M f (Control.code M q)) p) (mark : w=Γ.start ↔ p=0) :
    shift M.descOfTM.toTM (push M f) (Control.code M q) i w o p := by
  have ne : q≠M.qhalt := fun e => live ((congrArg (Control.code M) e).trans (Control.dense M).halt)
  rw [back] at old
  simpa only [shift,Control.query,back] using h q i w o p ne old mark

variable {j : ℕ} (A : TM j)

def address : Map (machine A).toTM := push (nativePackedCompilerTM A) (table A)
def located (m : Meta (machine A).toTM.Q) := atCell (address A m.state) m.workHead

theorem pins {m : Meta (machine A).toTM.Q} (fit : located A m)
    (whereAt : m.state=(zones A).readHi) : m.workHead=verdictAddr j := by
  rw [located,whereAt,address] at fit
  change atCell (push _ _ (Control.code _ (Control.native A).readHi)) _ at fit
  rw [back,target] at fit
  exact fit

theorem first (x : Qualified A) :
    located A (Stop.project (packet A x).w (viewMeta (packet A x).cfg)) := by
  rw [located,address]
  change atCell (push (nativePackedCompilerTM A) (table A)
    (Control.code _ (nativeCompilerCheckpoint A (machine A) (Shore.suffix x.val)).state)) _
  rw [back]
  trivial

theorem live_step (q : (machine A).toTM.Q) (i w o : Γ) (p : ℕ)
    (valid : (zones A).valid q) (live : q≠(machine A).toTM.qhalt)
    (old : atCell (address A q) p) (mark : w=Γ.start ↔ p=0) :
    shift (machine A).toTM (address A) q i w o p := by
  rcases valid with absurd | ⟨u,rfl,_⟩
  · exact absurd.elim
  exact cast_step (nativePackedCompilerTM A) (table A) (table_ok A) u i w o p live old mark

theorem project {D : TMDesc} {w} {f : Map D.toTM} (bound : cap D f<2^w)
    (m : Meta D.toTM.Q) (h : atCell (f m.state) m.workHead) :
    atCell (f (Stop.project w m).state) (Stop.project w m).workHead := by
  have h' := bounded _ bound m.state
  change atCell (f m.state) (Stop.clip w m.workHead)
  cases eq : f m.state with
  | none => trivial
  | some a =>
    rw [eq] at h h'
    change m.workHead=a at h
    rw [Stop.clip,h,Nat.fromBits_toBits (show a<2^w from h')]
    rfl

theorem rule (x : Qualified A) (big : cap (machine A) (address A)<2^(packet A x).w) :
    Across.Rule (packet A x) (zones A) (located A) where
  initial := first A x
  step := by
    intro m v val live old h _
    exact project big (Staged.after (packet A x) m v)
      (live_step A m.state ((packet A x).cfg.input.cells m.inputHead) (v (.inr false))
        (v (.inr true)) m.workHead val live old h)

theorem bound :
    ∃ k H, ∀ x : Qualified A, H≤length A x →
      ∃ G : RawCircuit, Across.shield (packet A x) (located A) G ∧
        G.length≤k*((packet A x).w+1) := by
  obtain ⟨K,filters⟩ := filter_linear (machine A) (zones A) false
  let L := 13*(states (machine A)).length+1
  refine ⟨L+K+1,cap (machine A) (address A),fun x l => ?_⟩
  have clk : (packet A x).w=2*length A x+3 := rfl
  have big : cap (machine A) (address A)<2^(packet A x).w :=
    lt_of_le_of_lt (by omega : cap (machine A) (address A)≤(packet A x).w) Nat.lt_two_pow_self
  have codec := (legal A x).1
  obtain ⟨G,u,k⟩ := Across.build codec (laws A) (start A x) (entry A x.val)
    (rule A x big) (table_print (address A) codec.fit big) (filters _ codec.fit)
  refine ⟨G,u,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact k.trans (Nat.add_le_add_left (by omega) _)

end
end CoastlineQ.Own.Anchor
#print axioms CoastlineQ.Own.Anchor.pins
#print axioms CoastlineQ.Own.Anchor.rule
#print axioms CoastlineQ.Own.Anchor.bound
