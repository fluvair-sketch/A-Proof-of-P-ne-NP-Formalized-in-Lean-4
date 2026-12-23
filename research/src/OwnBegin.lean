import OwnEnter
import OwnScans

/-! The packed run begins with the actual checkpoint input, not a
new empty input. The simulated machine reads its packet from the
output tape and has one extra work tape for the source verdict. -/
namespace CoastlineQ.Own.Begin
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A)

abbrev start := packetReplayCfg A (packet A x).cfg.input
  (A.retargetCfg (A.initCfg ((family A).packet x)))

theorem empty : (start A x).work=fun _ => Tape.init [] := by
  funext i
  change (if _ : i.val<j then Tape.init [] else Tape.init [])=Tape.init []
  split <;> rfl

theorem fresh : Motion.marked (M:=packedPacketReplayTM A) (Enter.beginReplay A x) :=
  ⟨Enter.input A x,fun _ => Tape.StartInvariant.init_nil,
    Tape.StartInvariant.init_ofBool ((family A).packet x)⟩

theorem room : metaAtMost (length A x+1) (viewMeta (Enter.beginReplay A x)) :=
  ⟨(Size.initial A x).1,Nat.zero_le _,Nat.zero_le _⟩

theorem corr : Corr (packetReplayTM A).toNTM 0 (Enter.beginReplay A x) (start A x) := by
  refine ⟨rfl,Nat.zero_le _,rfl,rfl,?_,?_,(Enter.input A x).2,(fresh A x).2.2.2⟩
  · rw [empty A x]
    exact simInvAt_init (j+1)
  rw [empty A x]
  intro _ p hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact Tape.init_nil_cells_succ m

variable {T : ℕ} {cf : Cfg j A.Q}

/-- Exact source time and the actual source output cell. -/
theorem source (r : A.reachesIn T (A.initCfg ((family A).packet x)) cf) :
    let f := packetReplayCfg A (packet A x).cfg.input (A.retargetCfg cf)
    (packetReplayTM A).reachesIn T (start A x) f ∧
      (f.work (Fin.last j)).cells 1=cf.output.cells 1 :=
  packet_replay_from_source A (packet A x).cfg.input (Enter.read A x)
    (Tape.StartInvariant.init_ofBool ((family A).packet x)) r

theorem sim (r : A.reachesIn T (A.initCfg ((family A).packet x)) cf) (h : A.halted cf) :
    ∃ z, (packetReplayTM A).reachesIn T (start A x) z ∧
      z.state=(packetReplayTM A).toNTM.qhalt ∧ z.input=(packet A x).cfg.input :=
  ⟨_,(source A x r).1,h,rfl⟩

end
end CoastlineQ.Own.Begin
#print axioms CoastlineQ.Own.Begin.corr
#print axioms CoastlineQ.Own.Begin.sim
#print axioms CoastlineQ.Own.Begin.room
#print axioms CoastlineQ.Own.Begin.fresh
