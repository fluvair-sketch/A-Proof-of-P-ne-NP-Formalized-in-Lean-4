import OwnVisit
import Complexitylib.Models.TuringMachine.Subroutines.MoveLeftStep

/-! Physical time from readHi through the final write.  The first
read moves an output head on the marker to cell one; a head already
away from the marker stays in place.  The two fetches and rewind
therefore also give an exact bound for unnormalized machines. -/
namespace CoastlineQ.Own.Visit
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

def remaining (o : Tape) := max 1 o.head + 4
def bit (w : Tape) := decide (decSymΓ w.read (w.move .right).read=Γ.one)

def finish (M : TM 1) (c : Cfg 1 M.Q) :=
  ∃ f, M.reachesIn (remaining c.output) c f ∧ M.halted f ∧
    f.output.cells 1=Γ.ofBool (bit (c.work 0))

theorem park_head (o : Tape) (h : o.StartInvariant) :
    (transitionTape o).head=max 1 o.head := by
  by_cases e : o.head=0
  · have l := one_le_head_transitionTape o h.1
    have u := head_transitionTape_le h.1 e.le
    omega
  rw [transitionTape_eq_self (h.read_ne_start (by omega))]
  omega

theorem fetch (j : ℕ) (i w o : Tape) (hi : i.StartInvariant)
    (hw : w.StartInvariant) (ho : o.StartInvariant) :
    finish (writePackedVerdictTM j) (verdictCfg j 1 0 .blank false i w o) := by
  let a := transitionInput i
  let b := w.move .right
  let d := transitionTape o
  have ai : a.read≠Γ.start := (hi.move _).2 _ (transitionInput_head_ge i hi.1)
  have bi : b.read≠Γ.start := (hw.move .right).2 _ (by simp [b,Tape.move])
  have od : d.StartInvariant := ho.writeAndMove _ _
  have di : d.read≠Γ.start := od.read_ne_start (one_le_head_transitionTape o ho.1)
  have wr := writeAndMove_readBack_of_startInvariant w hw .right
  simp only [Γw.toΓ] at wr
  have firstStep : (writePackedVerdictTM j).step (verdictCfg j 1 0 .blank false i w o)=
      some (verdictCfg j 2 0 w.read false a b d) := by
    simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,wr,a,b,d,transitionInput,transitionTape]
  have ui : a.move (idleDir a.read)=a := transitionInput_eq_self ai
  have uw := transitionTape_eq_self bi
  have uo := transitionTape_eq_self di
  unfold transitionTape at uw uo
  simp only [Γw.toΓ] at uw uo
  have second : (writePackedVerdictTM j).step (verdictCfg j 2 0 w.read false a b d)=
      some (verdictCfg j 3 0 .blank (bit w) a b d) := by
    simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,ui,uw,uo]
    rfl
  obtain ⟨p,result⟩ := packedVerdict_commit j (bit w) a b ai bi (max 1 o.head) d (park_head o ho) od
  exact ⟨_,.step firstStep (.step second p),rfl,result⟩

theorem up {B M : TM 1} (L : Control.Lift B M) {c : Cfg 1 B.Q}
    (h : finish B c) : finish M (Truth.embed L c) := by
  obtain ⟨f,p,b,v⟩ := h
  exact ⟨_,Truth.transport L p,(congrArg L.f (show f.state=B.qhalt from b)).trans L.halt,v⟩

variable {j : ℕ} (A : TM j)

theorem readout (c : Cfg 1 (machine A).toTM.Q) (hc : c.state=(zones A).readHi)
    (hi : c.input.StartInvariant) (hw : (c.work 0).StartInvariant) (ho : c.output.StartInvariant) :
    finish (machine A).toTM c := by
  have u := up (Control.ordinary (packedPacketReplayTM A) _)
    (fetch j c.input (c.work 0) c.output hi hw ho)
  have v := up (Control.fused cleanupReplayTM _) u
  have z := up (Control.ordinary nativePacketPrepTM _) v
  have y := up (Control.dense (nativePackedCompilerTM A)) z
  have e : (⟨(zones A).readHi,c.input,fun _ => c.work 0,c.output⟩ :
      Cfg 1 (machine A).toTM.Q)=c :=
    Cfg.ext hc.symm rfl (funext fun i => by rw [Subsingleton.elim i 0]) rfl
  exact e ▸ (show finish (machine A).toTM ⟨(zones A).readHi,c.input,fun _ => c.work 0,c.output⟩ from y)

variable (x : Qualified A) {t : ℕ} {c : Cfg 1 (machine A).toTM.Q}

theorem negative (r : (machine A).toTM.reachesIn t (packet A x).cfg c)
    (hc : c.state=(zones A).readHi) :
    ∃ f, (machine A).toTM.reachesIn (remaining c.output) c f ∧ (machine A).toTM.halted f ∧
      f.output.cells 1=Γ.zero ∧ bit (c.work 0)=false ∧ t+remaining c.output≤(packet A x).d := by
  have fresh := reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix x.val))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  obtain ⟨i,w,o⟩ := reachesIn_startInvariant r fresh.1 fresh.2.1 fresh.2.2
  obtain ⟨f,p,hf,hv⟩ := readout A c hc i (w 0) o
  obtain ⟨T,b,g,s,hg,h⟩ := nativeQuadraticPacket_rawReplay A 2 x.val x.property
  have full := (machine A).toTM.reachesIn_trans r p
  have same := Truth.unique full s hf hg
  have no : f.output.cells 1≠Γ.one := by
    rw [same]
    exact mt h.mpr (Shore.no x.property)
  have zero : bit (c.work 0)=false :=
    Bool.eq_false_iff.mpr (fun e => no (by rw [hv,e]; rfl))
  exact ⟨f,p,hf,by rw [hv,zero]; rfl,zero,
    ((machine A).toTM.reachesIn_le_halt full s hg).trans b⟩

/-- Every actual halt time, not merely a chosen deadline, determines
the sum of the visit time and the exact physical cost remaining. -/
theorem halt_time (r : (machine A).toTM.reachesIn t (packet A x).cfg c)
    (hc : c.state=(zones A).readHi) {T : ℕ} {f : Cfg 1 (machine A).toTM.Q}
    (s : (machine A).toTM.reachesIn T (packet A x).cfg f) (h : (machine A).toTM.halted f) :
    t+remaining c.output=T := by
  obtain ⟨_,p,hf,_⟩ := negative A x r hc
  have full := (machine A).toTM.reachesIn_trans r p
  exact Nat.le_antisymm ((machine A).toTM.reachesIn_le_halt full s h)
    ((machine A).toTM.reachesIn_le_halt s full hf)

theorem first_room :
    ∃ t, t+5≤(packet A x).d ∧ ∃ c, (machine A).toTM.reachesIn t (packet A x).cfg c ∧
      c.state=(zones A).readHi ∧ bit (c.work 0)=false := by
  obtain ⟨t,_,c,p,q⟩ := first A x
  obtain ⟨_,_,_,_,z,b⟩ := negative A x p q
  refine ⟨t,?_,c,p,q,z⟩
  unfold remaining at b
  omega

theorem five (r : (machine A).toTM.reachesIn t (packet A x).cfg c)
    (hc : c.state=(zones A).readHi) (one : c.output.head=1) :
    ∃ f, (machine A).toTM.reachesIn 5 c f ∧ (machine A).toTM.halted f ∧
      f.output.cells 1=Γ.zero ∧ t+5≤(packet A x).d := by
  obtain ⟨f,p,h,v,_,b⟩ := negative A x r hc
  have n : remaining c.output=5 := by rw [remaining,one]; rfl
  rw [n] at p b
  exact ⟨f,p,h,v,b⟩

end
end CoastlineQ.Own.Visit
#print axioms CoastlineQ.Own.Visit.readout
#print axioms CoastlineQ.Own.Visit.negative
#print axioms CoastlineQ.Own.Visit.halt_time
#print axioms CoastlineQ.Own.Visit.first_room
#print axioms CoastlineQ.Own.Visit.five
