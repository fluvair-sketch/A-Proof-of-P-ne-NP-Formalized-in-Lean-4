import Complexitylib.Models.TuringMachine.Subroutines.BinaryLength
import Complexitylib.Encoding.Pairing

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM

/-- Exact physical one-work counter endpoint, with independent head bound
for every reached configuration. No initial copy of the input is used. -/
theorem oneWorkBinaryLength_framed (x : List Bool) :
    let ctm : TM 1 := TM.binaryLengthTM 0
    (∃ c : Cfg 1 ctm.Q,
      ctm.reachesIn (TM.binaryLengthTime x.length) (ctm.initCfg x) c ∧
      ctm.halted c ∧ c.input.cells = (Tape.init (x.map Γ.ofBool)).cells ∧
      c.input.head = x.length + 1 ∧
      (c.work 0).cells 0 = Γ.start ∧
      (c.work 0).HasBinaryString x.length.bits ∧
      c.output = (Tape.init []).move Dir3.right) ∧
    (∀ c : Cfg 1 ctm.Q, ctm.reaches (ctm.initCfg x) c →
      (c.work 0).head ≤ 2 * x.length.size + 3) ∧
    TM.binaryLengthTime x.length ≤ 2 + x.length * (2 * x.length.size + 4) := by
  dsimp only
  have hframe := TM.binaryLengthTM_reachesIn_frame (0 : Fin 1) x
  obtain ⟨c, hr, hh, hi, hhI, hw, _, ho⟩ := hframe
  refine ⟨⟨c, hr, hh, hi, hhI, hw.1, hw.2, ho⟩, ?_, TM.binaryLengthTime_le _⟩
  intro cf hf
  exact ((TM.binaryLengthTM_hoareTimeSpace (0 : Fin 1) x).2
    (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init [])
    ⟨rfl, rfl, rfl⟩ cf hf).1 0

/-- A physical counter tape at the actual endpoint is a rewound packet-tail
source with the exact canonical bits and blank, not a mathematical length tag. -/
theorem canonicalCounter_packet_tail (d : List Bool) (p : Nat) :
    let x := d ++ List.replicate p false
    let ctm : TM 1 := TM.binaryLengthTM 0
    ∃ c : Cfg 1 ctm.Q,
      ctm.reachesIn (TM.binaryLengthTime x.length) (ctm.initCfg x) c ∧
      ctm.halted c ∧
      (c.work 0).HasBinaryString ((pair d x.length.bits).drop (2*d.length+2)) := by
  dsimp only
  let x := d ++ List.replicate p false
  obtain ⟨⟨c, hr, hh, _, _, _, hb, _⟩, _⟩ := oneWorkBinaryLength_framed x
  have hp : (pair d x.length.bits).drop (2*d.length+2) = x.length.bits := by
    rw [pair, ← delimit_length]
    simp
  refine ⟨c, hr, hh, ?_⟩
  rwa [hp]

/-- Append a rewound physical work word to an already positioned output.
The original input is not consulted and no tape besides work 0 is used. -/
def appendWorkTailTM : TM 1 where
  Q := Bool
  qstart := false
  qhalt := true
  δ := fun q ih wh oh =>
    match wh 0 with
    | .zero => (q, fun _ => .zero, .zero, idleDir ih, fun _ => .right, .right)
    | .one => (q, fun _ => .one, .one, idleDir ih, fun _ => .right, .right)
    | .blank => allIdle true ih wh oh
    | .start => allIdle q ih wh oh
  δ_right_of_start := by
    intro q ih wh oh
    cases h : wh 0
    · exact ⟨idleDir_right_of_start, fun _ _ => rfl, fun _ => rfl⟩
    · exact ⟨idleDir_right_of_start, fun _ _ => rfl, fun _ => rfl⟩
    · exact rightOfStart_allIdle ih wh oh
    · exact rightOfStart_allIdle ih wh oh

theorem appendWorkTail_reaches :
    ∀ (bs pre : List Bool) (c : Cfg 1 appendWorkTailTM.Q),
      c.state = false → c.input.read ≠ Γ.start →
      (c.work 0).HasBinarySuffix bs → c.output.HasBinaryPrefix pre →
      ∃ c',
        appendWorkTailTM.reachesIn (bs.length+1) c c' ∧
        appendWorkTailTM.halted c' ∧ c'.input = c.input ∧
        (c'.work 0).cells = (c.work 0).cells ∧
        c'.output.HasBinaryPrefix (pre ++ bs) := by
  intro bs
  induction bs with
  | nil =>
    intro pre c hc hi hw ho
    have hwr : (c.work 0).read = Γ.blank := hw.read_nil
    have hor : c.output.read = Γ.blank := ho.read_blank
    let cf : Cfg 1 Bool := { c with state := true }
    have he : appendWorkTailTM.step c = some cf := by
      have hwc : ∀ i : Fin 1, c.work i = c.work 0 := fun i => by rw [Subsingleton.elim i 0]
      have hwkeep : (c.work 0).writeAndMove Γ.blank .stay = c.work 0 := by
        simpa [hwr, readBackWrite, Γw.toΓ, Tape.move] using
          TM.writeAndMove_readBack (c.work 0) (by rw [hwr]; decide) .stay
      have hokeep : c.output.writeAndMove Γ.blank .stay = c.output := by
        simpa [hor, readBackWrite, Γw.toΓ, Tape.move] using
          TM.writeAndMove_readBack c.output (by rw [hor]; decide) .stay
      simp [TM.step, hc, appendWorkTailTM, hwr, hor, allIdle, cf,
        idleDir, hi, Γw.toΓ, Tape.move, hwc, hwkeep, hokeep]
      exact funext (fun i => (hwc i).symm)
    refine ⟨cf, .step he .zero, rfl, rfl, rfl, ?_⟩
    simpa [cf] using ho
  | cons b bs ih =>
    intro pre c hc hi hw ho
    have hwr : (c.work 0).read = Γ.ofBool b := hw.read_cons
    let c1 : Cfg 1 Bool :=
      { state := false, input := c.input
        work := fun _ => (c.work 0).move Dir3.right
        output := c.output.writeAndMove (Γ.ofBool b) Dir3.right }
    have he : appendWorkTailTM.step c = some c1 := by
      have hwc : ∀ i : Fin 1, c.work i = c.work 0 := fun i => by rw [Subsingleton.elim i 0]
      have hsame : (c.work 0).write (Γ.ofBool b) = c.work 0 := by
        have h := TM.write_readBack (c.work 0) (by rw [hwr]; cases b <;> decide)
        cases b <;> simpa [hwr, Γ.ofBool, readBackWrite, Γw.toΓ] using h
      cases b <;> simp [Γ.ofBool] at hsame <;>
        simp [TM.step, hc, appendWorkTailTM, hwr, c1,
          Γ.ofBool, Γw.toΓ, idleDir, hi, Tape.move, hwc, hsame]
    have hw1 : (c1.work 0).HasBinarySuffix bs := hw.move_right_cons
    have ho1 : c1.output.HasBinaryPrefix (pre ++ [b]) :=
      Tape.hasBinaryPrefix_write_bit b ho
    obtain ⟨cf, hf, hh, hif, hwf, hof⟩ := ih (pre ++ [b]) c1 rfl hi hw1 ho1
    refine ⟨cf, ?_, hh, hif, hwf, ?_⟩
    · simpa using TM.reachesIn.step he hf
    · simpa [List.append_assoc] using hof

theorem appendWorkTail_reaches_head :
    ∀ (bs pre : List Bool) (c : Cfg 1 appendWorkTailTM.Q),
      c.state = false → c.input.read ≠ Γ.start →
      (c.work 0).HasBinarySuffix bs → c.output.HasBinaryPrefix pre →
      ∃ c',
        appendWorkTailTM.reachesIn (bs.length+1) c c' ∧
        appendWorkTailTM.halted c' ∧ c'.input = c.input ∧
        (c'.work 0).cells = (c.work 0).cells ∧
        (c'.work 0).head = (c.work 0).head + bs.length ∧
        c'.output.HasBinaryPrefix (pre ++ bs) := by
  intro bs
  induction bs with
  | nil =>
    intro pre c hc hi hw ho
    have hwr : (c.work 0).read = Γ.blank := hw.read_nil
    have hor : c.output.read = Γ.blank := ho.read_blank
    let cf : Cfg 1 Bool := { c with state := true }
    have he : appendWorkTailTM.step c = some cf := by
      have hwc : ∀ i : Fin 1, c.work i = c.work 0 := fun i => by rw [Subsingleton.elim i 0]
      have hwkeep : (c.work 0).writeAndMove Γ.blank .stay = c.work 0 := by
        simpa [hwr, readBackWrite, Γw.toΓ, Tape.move] using
          TM.writeAndMove_readBack (c.work 0) (by rw [hwr]; decide) .stay
      have hokeep : c.output.writeAndMove Γ.blank .stay = c.output := by
        simpa [hor, readBackWrite, Γw.toΓ, Tape.move] using
          TM.writeAndMove_readBack c.output (by rw [hor]; decide) .stay
      simp [TM.step, hc, appendWorkTailTM, hwr, hor, allIdle, cf,
        idleDir, hi, Γw.toΓ, Tape.move, hwc, hwkeep, hokeep]
      exact funext (fun i => (hwc i).symm)
    refine ⟨cf, .step he .zero, rfl, rfl, rfl, by simp [cf], ?_⟩
    simpa [cf] using ho
  | cons b bs ih =>
    intro pre c hc hi hw ho
    have hwr : (c.work 0).read = Γ.ofBool b := hw.read_cons
    let c1 : Cfg 1 Bool :=
      { state := false, input := c.input
        work := fun _ => (c.work 0).move Dir3.right
        output := c.output.writeAndMove (Γ.ofBool b) Dir3.right }
    have he : appendWorkTailTM.step c = some c1 := by
      have hwc : ∀ i : Fin 1, c.work i = c.work 0 := fun i => by rw [Subsingleton.elim i 0]
      have hsame : (c.work 0).write (Γ.ofBool b) = c.work 0 := by
        have h := TM.write_readBack (c.work 0) (by rw [hwr]; cases b <;> decide)
        cases b <;> simpa [hwr, Γ.ofBool, readBackWrite, Γw.toΓ] using h
      cases b <;> simp [Γ.ofBool] at hsame <;>
        simp [TM.step, hc, appendWorkTailTM, hwr, c1,
          Γ.ofBool, Γw.toΓ, idleDir, hi, Tape.move, hwc, hsame]
    have hw1 : (c1.work 0).HasBinarySuffix bs := hw.move_right_cons
    have ho1 : c1.output.HasBinaryPrefix (pre ++ [b]) :=
      Tape.hasBinaryPrefix_write_bit b ho
    obtain ⟨cf, hf, hh, hif, hwf, hhf, hof⟩ := ih (pre ++ [b]) c1 rfl hi hw1 ho1
    refine ⟨cf, ?_, hh, hif, hwf, ?_, ?_⟩
    · simpa using TM.reachesIn.step he hf
    · simp [c1, Tape.move] at hhf ⊢; omega
    · simpa [List.append_assoc] using hof

/-- At the true one-work counter endpoint, append the length suffix to an
external tape already carrying the *native descriptor prefix of the pair*.
Both exact physical runs are exhibited. The only missing handoff here is
the construction of that descriptor-output prefix and its preservation
during the counter phase. -/
theorem binaryLength_then_emit_packet (d : List Bool) (p : Nat) (out : Tape)
    (hout : out.HasBinaryPrefix (delimit d)) :
    let x := d ++ List.replicate p false
    let counter : TM 1 := TM.binaryLengthTM 0
    ∃ c : Cfg 1 counter.Q,
      counter.reachesIn (TM.binaryLengthTime x.length) (counter.initCfg x) c ∧
      counter.halted c ∧
      let s : Cfg 1 appendWorkTailTM.Q :=
        { state := appendWorkTailTM.qstart, input := c.input, work := c.work, output := out }
      ∃ c',
        appendWorkTailTM.reachesIn (x.length.bits.length + 1) s c' ∧
        appendWorkTailTM.halted c' ∧ c'.output.HasBinaryPrefix (pair d x.length.bits) ∧
        (∀ (t : Nat) (cs : Cfg 1 appendWorkTailTM.Q), appendWorkTailTM.reachesIn t s cs →
          (cs.work 0).head ≤ x.length.bits.length + 2) := by
  dsimp only
  let x := d ++ List.replicate p false
  obtain ⟨⟨c, hreach, hhalt, hcells, hhead, _, hb, _⟩, _⟩ :=
    oneWorkBinaryLength_framed x
  let s : Cfg 1 appendWorkTailTM.Q :=
    { state := appendWorkTailTM.qstart, input := c.input, work := c.work, output := out }
  have hi : s.input.read ≠ Γ.start := by
    change c.input.cells c.input.head ≠ Γ.start
    rw [hcells, hhead]
    exact Tape.init_ofBool_cells_ne_start x (x.length + 1) (by omega)
  obtain ⟨cf, hf, hh, _, _, hp⟩ :=
    appendWorkTail_reaches x.length.bits (delimit d) s rfl hi hb.hasBinarySuffix hout
  refine ⟨c, hreach, hhalt, cf, hf, hh, hp, ?_⟩
  intro t cs hs
  have ht := appendWorkTailTM.reachesIn_le_halt hs hf hh
  have hw := appendWorkTailTM.work_head_reachesIn_bound hs 0
  change (cs.work 0).head ≤ (c.work 0).head + t at hw
  have hhead1 := hb.1
  change (cs.work 0).head ≤ x.length.bits.length + 2
  omega

#print axioms binaryLength_then_emit_packet
#print axioms appendWorkTail_reaches_head
#print axioms appendWorkTail_reaches
#print axioms oneWorkBinaryLength_framed
#print axioms canonicalCounter_packet_tail
end PNPBlueprint.FixedAlternation
