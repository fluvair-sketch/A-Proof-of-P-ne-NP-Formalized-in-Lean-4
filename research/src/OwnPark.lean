import OwnParkPrint
import OwnColorSim
import OwnAnchorRule

/-! A single genuine header for the old high/low pair. It depends
only on the normalized short program, not on the padding, clock,
tested circuit, or valuation. -/
namespace CoastlineQ.Own.Park
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native
open PNPBlueprint.FixedAlternation
open Quant
open scoped Classical
noncomputable section

variable (M : TM 1)

def lift (F : Color M.Q) : Color M.descOfTM.toTM.Q where
  valid := Function.extend (Control.code M) F.valid (fun _ => False)
  one := Function.extend (Control.code M) F.one (fun _ => False)

theorem life (F : Color M.Q) (q : M.Q) :
    (lift M F).valid (Control.code M q) = F.valid q :=
  (Control.dense M).inj.extend_apply F.valid (fun _ => False) q

theorem tag (F : Color M.Q) (q : M.Q) :
    (lift M F).one (Control.code M q) = F.one q :=
  (Control.dense M).inj.extend_apply F.one (fun _ => False) q

theorem lifted (F : Color M.Q) (ok : legal M F) :
    legal M.descOfTM.toTM (lift M F) := by
  intro x i w o live old
  have exists_q : ∃ q, Control.code M q=x := by
    by_contra no
    have zero : (lift M F).valid x=False := Function.extend_apply' F.valid (fun _ => False) x no
    rw [zero] at old
    exact old
  obtain ⟨q,rfl⟩ := exists_q
  have h : q≠M.qhalt :=
    fun e => live ((congrArg (Control.code M) e).trans (Control.dense M).halt)
  rw [life] at old
  simpa only [Step,Control.query,life,tag] using ok q i w o h old

variable {j : ℕ} (A : TM j)

def origin := (encodeDesc (machine A)).length+1
def colors : Color (machine A).toTM.Q := lift (nativePackedCompilerTM A) (native A)
def fixed (m : Meta (machine A).toTM.Q) := park (colors A) (origin A) m ∧ Anchor.located A m
def header : Meta (machine A).toTM.Q :=
  ⟨(zones A).readHi,origin A,verdictAddr j,1⟩

theorem head (x : Qualified A) : (packet A x).cfg.input.head = origin A := rfl

theorem real (x : Qualified A) : (packet A x).cfg.input.cells (origin A)≠Γ.start := by
  have h := reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix x.val))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil
  exact h.1.2 _ (Nat.succ_pos _)

theorem pins {m : Meta (machine A).toTM.Q} (f : fixed A m) (q : m.state=(zones A).readHi) :
    m=header A := by
  obtain ⟨⟨a,_,b⟩,c⟩ := f
  have w := Anchor.pins A c q
  have out : m.outHead=1 := by
    apply b
    rw [q,colors]
    change (lift _ _).one (Control.code _ (Control.native A).readHi)
    rw [tag]
    exact Or.inr rfl
  cases m
  simp only [header] at *
  congr

theorem clip {w i : ℕ} (small : i<2^w) : Stop.clip w i=i :=
  Nat.fromBits_toBits small

theorem step_output {old fresh : Prop} {i o : Γ} {di d : Dir3} {p : ℕ}
    (pass : Pass old fresh i o di d) (marker : o=Γ.start ↔ p=0)
    (one : old → p=1) (tag : fresh) :
    moveIndex p d=1 := by
  obtain ⟨u,v⟩ := pass.2 tag
  rw [u,Anchor.idle marker]
  rcases v with s | t
  · rw [marker.mp s];rfl
  rw [one t];rfl

theorem init (x : Qualified A) (small : origin A<2^(packet A x).w) :
    park (colors A) (origin A) (Stop.project (packet A x).w (viewMeta (packet A x).cfg)) := by
  refine ⟨clip small,?_⟩
  let q := (nativeCompilerCheckpoint A (machine A) (Shore.suffix x.val)).state
  change (lift _ (native A)).valid (Control.code _ q) ∧
    ((lift _ (native A)).one (Control.code _ q) → _)
  rw [life,tag]
  exact ⟨rfl,False.elim⟩

theorem parked_rule (norm : Reset.marked A) (x : Qualified A)
    (small : origin A<2^(packet A x).w) :
    Across.Rule (packet A x) (zones A) (park (colors A) (origin A)) where
  initial := init A x small
  step := by
    intro m v _ live old _ omark
    obtain ⟨p,valid,out⟩ := old
    let i := (packet A x).cfg.input.cells m.inputHead
    have inp : i≠Γ.start := by unfold i; rw [p]; exact real A x
    let d := (machine A).toTM.δ m.state i (fun _ => v (.inr false)) (v (.inr true))
    obtain ⟨next,h⟩ := lifted _ (native A) (native_ok A norm)
      m.state i (v (.inr false)) (v (.inr true)) live valid
    refine ⟨?_,next,fun need => ?_⟩
    · change Stop.clip (packet A x).w (moveIndex m.inputHead d.2.2.2.1) = origin A
      have dir : d.2.2.2.1=idleDir i := h.1
      rw [dir,idleDir,ite_eq_right inp,moveIndex,p,clip small]
    · change Stop.clip (packet A x).w (moveIndex m.outHead d.2.2.2.2.2)=1
      have hit : moveIndex m.outHead d.2.2.2.2.2=1 := step_output h omark out need
      rw [hit,clip (Nat.one_lt_two_pow (show (packet A x).w≠0 by
        change 2*length A x+3≠0;omega))]

theorem rule (norm : Reset.marked A) (x : Qualified A)
    (small : origin A<2^(packet A x).w)
    (big : Anchor.cap (machine A) (Anchor.address A)<2^(packet A x).w) :
    Across.Rule (packet A x) (zones A) (fixed A) := by
  have left := parked_rule A norm x small
  have right := Anchor.rule A x big
  exact ⟨⟨left.initial,right.initial⟩,fun m v z h old w o =>
    ⟨left.step m v z h old.1 w o,right.step m v z h old.2 w o⟩⟩

theorem paid (norm : Reset.marked A) :
    ∃ k H, ∀ x : Qualified A, H≤length A x →
      ∃ G : RawCircuit, Across.shield (packet A x) (fixed A) G ∧
        G.length≤k*((packet A x).w+1) := by
  obtain ⟨K,filters⟩ := filter_linear (machine A) (zones A) false
  let L := (Anchor.states (machine A)).length
  refine ⟨(14*L+16)+(13*L+1)+K+2,max (origin A) (Anchor.cap (machine A) (Anchor.address A)),
    fun x l => ?_⟩
  have clk : (packet A x).w=2*length A x+3 := rfl
  have small : origin A<2^(packet A x).w :=
    lt_of_le_of_lt (by omega : origin A≤(packet A x).w) Nat.lt_two_pow_self
  have big : Anchor.cap (machine A) (Anchor.address A)<2^(packet A x).w :=
    lt_of_le_of_lt (by omega : Anchor.cap (machine A) (Anchor.address A)≤(packet A x).w)
      Nat.lt_two_pow_self
  have codec := (Own.legal A x).1
  have test := (print (colors A) codec.fit small).both (Anchor.table_print (Anchor.address A) codec.fit big)
  obtain ⟨G,u,k⟩ := Across.build codec (laws A) (start A x) (entry A x.val)
    (rule A norm x small big) test (filters _ codec.fit)
  refine ⟨G,u,k.trans ?_⟩
  change (14*L+16)*((packet A x).w+1)+(13*L+1)*((packet A x).w+1)+1+
    K*((packet A x).w+1)+1≤_
  nlinarith

end
end CoastlineQ.Own.Park
#print axioms CoastlineQ.Own.Park.lifted
#print axioms CoastlineQ.Own.Park.pins
#print axioms CoastlineQ.Own.Park.rule
#print axioms CoastlineQ.Own.Park.paid
