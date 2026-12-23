import PNPBlueprint.SingleClockNativePrep
import Complexitylib.Models.TuringMachine.Hoare.Space
import Complexitylib.Models.TuringMachine.SpaceTime.Internal.Reachability

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM

private theorem rewind_nonleft_output : (rewindInputTM (n := 1)).IsTransducer := by
  intro q i w o
  have ho : idleDir o ≠ .left := by unfold idleDir; split <;> decide
  cases q <;> by_cases hi : i = Γ.start <;>
    simp [rewindInputTM, allIdle, hi, ho]

private theorem tail_nonleft_output : appendWorkTailTM.IsTransducer := by
  intro q i w o
  cases hw : w 0 <;> simp [appendWorkTailTM, hw, allIdle, idleDir]
  all_goals split <;> decide

private theorem prefix_nonleft_output : nativePrefixEmitTM.IsTransducer := by
  rintro ⟨q,p,a,b⟩ i w o
  have hi : idleDir o ≠ .left := by unfold idleDir; split <;> decide
  by_cases h0 : p = 0
  · cases i <;> simp [nativePrefixEmitTM, h0, allReadBack, hi]
  by_cases h1 : p = 1
  · simp [nativePrefixEmitTM, h0, h1]
  by_cases h2 : p = 2
  · cases i <;> simp [nativePrefixEmitTM, h0, h1, h2, allReadBack, hi]
  by_cases h3 : p = 3
  · simp [nativePrefixEmitTM, h0, h1, h2, h3]
  by_cases h4 : p = 4 <;> simp [nativePrefixEmitTM, h0, h1, h2, h3, h4]

theorem nativePacketPrep_isTransducer : nativePacketPrepTM.IsTransducer :=
  (binaryLengthTM_isTransducer (0 : Fin 1)).seqTM
    (rewind_nonleft_output.seqTM (prefix_nonleft_output.seqTM tail_nonleft_output))

private theorem workfree_output_mono {k : Nat} {tm : TM k}
    (hT : tm.IsTransducer) {t : Nat} {c cf : Cfg k tm.Q}
    (hr : tm.reachesIn t c cf) : c.output.head ≤ cf.output.head := by
  induction hr with
  | zero => exact le_rfl
  | @step c c' cf t hs _ ih =>
    apply Nat.le_trans _ ih
    have hd := hT c.state c.input.read (fun i => (c.work i).read) c.output.read
    by_cases hh : c.state = tm.qhalt
    · simp [TM.step, hh] at hs
    · simp only [TM.step, hh, if_false, Option.some.injEq] at hs
      rw [← hs]
      let d := (tm.δ c.state c.input.read (fun i => (c.work i).read) c.output.read).2.2.2.2.2
      change d ≠ Dir3.left at hd
      change c.output.head ≤ ((c.output.write _).move d).head
      cases hd' : d
      · exact (hd hd').elim
      · simp [Tape.move, Tape.write]; split <;> simp
      · simp [Tape.move, Tape.write]; split <;> simp

/-- Physical space report from the actual initial configuration; both
writable heads are bounded at every reached prefix, not merely at halt. -/
theorem nativePacketPrep_mutableBounds (d : TMDesc) (junk : List Bool)
    (t : Nat) (c : Cfg 1 nativePacketPrepTM.Q)
    (hr : nativePacketPrepTM.reachesIn t
      (nativePacketPrepTM.initCfg (encodeDesc d ++ junk)) c) :
    let x := encodeDesc d ++ junk
    (c.work 0).head ≤ nativePacketWorkBound d junk ∧
      c.output.head ≤ (pair (encodeDesc d) x.length.bits).length + 1 := by
  let x := encodeDesc d ++ junk
  have hw := nativePacketPrep_workSafety d junk
    (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init [])
    ⟨rfl,rfl,rfl⟩ c (TM.reaches_of_reachesIn hr)
  obtain ⟨cf,u,_,hf,hh,hp⟩ := nativePacketPrep_hoare d junk
    (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init []) ⟨rfl,rfl,rfl⟩
  have htu := nativePacketPrepTM.reachesIn_le_halt hr hf hh
  obtain ⟨c', hpre, hrest⟩ := nativePacketPrepTM.reachesIn_prefix_internal hf htu
  have hcc : c = c' := TM.reachesIn_right_unique hr hpre
  refine ⟨hw, ?_⟩
  rw [hcc]
  have hm := workfree_output_mono nativePacketPrep_isTransducer hrest
  exact hm.trans_eq hp.1

#print axioms nativePacketPrep_mutableBounds
end PNPBlueprint.FixedAlternation
