import PNPBlueprint.SingleClockNativeCompiler

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM

private def srcRewindCfg (q : RewindPhase) (inp work out : Tape) :
    Cfg 1 (rewindInputTM (n:=1)).Q :=
  ⟨q,inp,fun _ => work,out⟩

private theorem snapshot_idle (t : Tape) (h : t.read ≠ Γ.start) :
    t.writeAndMove (readBackWrite t.read).toΓ (idleDir t.read) = t := by
  rw [writeAndMove_readBack t h]; simp [idleDir,h,Tape.move]

private theorem srcRewindStep (inp work out : Tape)
    (hw : work.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    (rewindInputTM (n:=1)).step (srcRewindCfg .moveLeft inp work out) =
      some (srcRewindCfg (if inp.read = Γ.start then .moveRight else .moveLeft)
        (inp.move (moveLeftDir inp.read)) work out) := by
  have hw' := snapshot_idle work hw
  have ho' := snapshot_idle out ho
  simp only [Γw.toΓ] at hw' ho'
  by_cases h : inp.read = Γ.start <;>
    simp [TM.step,rewindInputTM,srcRewindCfg,h,moveLeftDir,Γw.toΓ,hw',ho']

private theorem srcRewindEnd (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw : work.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    (rewindInputTM (n:=1)).step (srcRewindCfg .moveRight inp work out) =
      some (srcRewindCfg .done inp work out) := by
  have hw' := snapshot_idle work hw
  have ho' := snapshot_idle out ho
  have hi' : inp.move (idleDir inp.read) = inp := by simp [idleDir,hi,Tape.move]
  simp only [Γw.toΓ] at hw' ho'
  simp [TM.step,rewindInputTM,srcRewindCfg,Γw.toΓ,hw',ho',hi']

private theorem srcRewind_run (work out : Tape)
    (hw : work.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    ∀ n (inp : Tape), inp.head = n → inp.StartInvariant →
      (rewindInputTM (n:=1)).reachesIn (n+2)
        (srcRewindCfg .moveLeft inp work out)
        (srcRewindCfg .done {inp with head := 1} work out) := by
  intro n
  induction n with
  | zero =>
      intro inp hn hi
      have hread : inp.read = Γ.start := by rw [Tape.read,hn]; exact hi.1
      have h1 := srcRewindStep inp work out hw ho
      have he : inp.move .right = {inp with head := 1} := by simp [Tape.move,hn]
      have h2 := srcRewindEnd (inp.move .right) work out
        ((hi.move .right).2 _ (by simp [Tape.move])) hw ho
      simp [hread,moveLeftDir,he] at h1
      rw [he] at h2
      exact .step h1 (.step h2 .zero)
  | succ n ih =>
      intro inp hn hi
      have hr : inp.read ≠ Γ.start := hi.2 _ (by omega)
      have h1 := srcRewindStep inp work out hw ho
      have hhead : (inp.move .left).head = n := by simp [Tape.move,hn]
      have hh := ih (inp.move .left) hhead (hi.move .left)
      have he : {inp.move .left with head := 1} = {inp with head := 1} :=
        Tape.ext rfl (Tape.move_cells inp .left)
      rw [he] at hh
      simp [hr,moveLeftDir] at h1
      exact .step h1 hh

theorem stockInputRewind_exact (inp work out : Tape) (hi : inp.StartInvariant)
    (hw : work.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    (rewindInputTM (n:=1)).reachesIn (inp.head+2)
      ⟨(rewindInputTM (n:=1)).qstart, inp, fun _ => work,out⟩
      ⟨(rewindInputTM (n:=1)).qhalt, {inp with head := 1}, fun _ => work,out⟩ :=
  srcRewind_run work out hw ho _ inp rfl hi

/-- Physical tape state recovered from the literal header and native binary
length. The long read-only input is represented here by its exact tape. -/
def prepCheckpoint {d : TMDesc} (junk : List Bool) : Cfg 1 nativePacketPrepTM.Q :=
  let x := encodeDesc d ++ junk
  let bits := x.length.bits
  ⟨nativePacketPrepTM.qhalt,
    { Tape.init (x.map Γ.ofBool) with head := (encodeDesc d).length+1 },
    fun _ => { Tape.init (bits.map Γ.ofBool) with head := bits.length+1 },
    { Tape.init ((pair (encodeDesc d) bits).map Γ.ofBool) with
      head := (pair (encodeDesc d) bits).length+1 }⟩

private theorem one_work_eq {A : Type} (w : Fin 1 → A) : (fun _ => w 0) = w :=
  funext fun i => by rw [Subsingleton.elim i 0]

/-- Exact time, halt label, complete absolute head positions, and physical
contents on the actual native preparation prefix. -/
theorem nativePacketPrep_checkpoint_exact (d : TMDesc) (junk : List Bool) :
    let x := encodeDesc d ++ junk
    nativePacketPrepTM.reachesIn
      (nativePackedPrepCost (encodeDesc d).length x.length x.length.bits.length)
      (nativePacketPrepTM.initCfg x) (prepCheckpoint (d:=d) junk) := by
  dsimp only
  let x := encodeDesc d ++ junk
  let B := binaryLengthTM (0 : Fin 1)
  let R := rewindInputTM (n := 1)
  let E := nativePrefixEmitTM
  let A := appendWorkTailTM
  obtain ⟨c,hB,hBh,hcells,hhead,hwork,_,houtput⟩ :=
    binaryLengthTM_reachesIn_frame (0 : Fin 1) x
  let I₁ := {c.input with head:=1}
  have hI₁ : I₁ = (Tape.init (x.map Γ.ofBool)).move .right := Tape.ext rfl hcells
  have hI₀ : c.input.StartInvariant := by
    have hv := Tape.StartInvariant.init_ofBool x
    exact ⟨by rw [hcells]; exact hv.1,fun j hj => by rw [hcells]; exact hv.2 j hj⟩
  have hIb : c.input.read ≠ Γ.start := hI₀.2 _ (by omega)
  have hWb : (c.work 0).read ≠ Γ.start :=
    hwork.2.hasBinarySuffix.2.2.2 _ hwork.2.hasBinarySuffix.1
  have hOb : c.output.read ≠ Γ.start := by rw [houtput]; decide
  have hWB : ∀ i, (c.work i).read ≠ Γ.start := by intro i; rw [Subsingleton.elim i 0]; exact hWb
  have hBseam := phaseTransition_eq_self_of_reads_ne_start hIb hWB hOb
  have hR := stockInputRewind_exact c.input (c.work 0) c.output hI₀ hWb hOb
  rw [hhead,one_work_eq c.work] at hR
  let C₁ : Cfg 1 R.Q := ⟨R.qhalt,I₁,c.work,c.output⟩
  have hsuf : I₁.HasBinarySuffix x := by rw [hI₁]; exact Tape.init_move_right_hasBinarySuffix x
  have hRseam := phaseTransition_eq_self_of_reads_ne_start
    (hsuf.2.2.2 _ hsuf.1) hWB hOb
  have ho : c.output.HasBinaryPrefix [] := by rw [houtput]; exact Tape.init_nil_move_right_hasBinaryPrefix_nil
  obtain ⟨c₂,hE,hEh,hjunk,hI₂,hH₂,hW₂,hO₂⟩ :=
    nativePrefixEmit_framed d junk [] I₁ (c.work 0) c.output hsuf hWb ho
  rw [one_work_eq c.work] at hE
  have hw₂ : (c₂.work 0).HasBinaryNat x.length := hW₂ ▸ hwork
  have ho₂ : c₂.output.HasBinaryPrefix (delimit (encodeDesc d)) := by simpa using hO₂
  have hw₂b : ∀ i, (c₂.work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0,hW₂]; exact hWb
  have hESeam := phaseTransition_eq_self_of_reads_ne_start
    (hjunk.2.2.2 _ hjunk.1) hw₂b (by rw [ho₂.read_blank]; decide)
  let s : Cfg 1 A.Q := ⟨A.qstart,c₂.input,c₂.work,c₂.output⟩
  obtain ⟨c₃,hA,hAh,hI₃,hW₃,hH₃,hO₃⟩ :=
    appendWorkTail_reaches_head x.length.bits (delimit (encodeDesc d)) s rfl
      (hjunk.2.2.2 _ hjunk.1) hw₂.2.hasBinarySuffix ho₂
  have hA₁ := seqTM_reachesIn_of_reachesIn E A hE hEh (by
    rw [hESeam.1,hESeam.2.1,hESeam.2.2]; exact hA)
  have hA₂ := seqTM_reachesIn_of_reachesIn R (seqTM E A) hR
    (show R.halted C₁ by rfl) (by
      change (seqTM E A).reachesIn _ ⟨(seqTM E A).qstart,
        transitionInput I₁,fun i => transitionTape (c.work i),transitionTape c.output⟩ _
      rw [hRseam.1,hRseam.2.1,hRseam.2.2]; exact hA₁)
  have hA₃ := seqTM_reachesIn_of_reachesIn B (seqTM R (seqTM E A)) hB hBh (by
    rw [hBseam.1,hBseam.2.1,hBseam.2.2]; exact hA₂)
  have hhalt : c₃.state = A.qhalt := hAh
  have hinitO : c₃.output.StartInvariant :=
    (reachesIn_startInvariant hA₃ (Tape.StartInvariant.init_ofBool x)
      (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).2.2
  have he : (phase2Wrap B (seqTM R (seqTM E A))
      (phase2Wrap R (seqTM E A) (phase2Wrap E A c₃))) = prepCheckpoint (d:=d) junk := by
    apply Cfg.ext
    · change Sum.inr (Sum.inr (Sum.inr c₃.state)) = _
      rw [hhalt]; rfl
    · apply Tape.ext
      · change c₃.input.head = (encodeDesc d).length+1
        change c₃.input = c₂.input at hI₃
        rw [hI₃,hH₂]
        change 1+(encodeDesc d).length = (encodeDesc d).length+1
        omega
      · change c₃.input.cells = _
        change c₃.input = c₂.input at hI₃
        rw [hI₃,hI₂]
        exact hcells
    · funext i
      rw [Subsingleton.elim i 0]
      apply Tape.ext
      · change (c₃.work 0).head = x.length.bits.length+1
        change (c₃.work 0).head = (c₂.work 0).head + x.length.bits.length at hH₃
        rw [hH₃,hw₂.2.1]
        omega
      · change (c₃.work 0).cells = (Tape.init (x.length.bits.map Γ.ofBool)).cells
        change (c₃.work 0).cells = (c₂.work 0).cells at hW₃
        rw [hW₃, Tape.eq_init_move_right_of_hasBinaryString hw₂.2 hw₂.1]
        rfl
    · apply Tape.ext
      · exact hO₃.1
      · exact hO₃.cells_eq_init hinitO.1
  rwa [he] at hA₃

/-- The compiler's genuine phase-1 terminal configuration; the residual
has not taken its first step. -/
noncomputable def nativeCompilerCheckpoint {k : Nat} (D : TM k)
    (d : TMDesc) (junk : List Bool) : Cfg 1 (nativePackedCompilerTM D).Q :=
  phase1Wrap nativePacketPrepTM (fusedSeqTM cleanupReplayTM (packetDecisionTM D))
    (prepCheckpoint (d:=d) junk)

theorem nativeCompiler_checkpoint_exact {k : Nat} (D : TM k)
    (d : TMDesc) (junk : List Bool) :
    let x := encodeDesc d ++ junk
    (nativePackedCompilerTM D).reachesIn
      (nativePackedPrepCost (encodeDesc d).length x.length x.length.bits.length)
      ((nativePackedCompilerTM D).initCfg x) (nativeCompilerCheckpoint D d junk) :=
  seqTM_reachesIn_phase1Wrap nativePacketPrepTM
    (fusedSeqTM cleanupReplayTM (packetDecisionTM D))
    (nativePacketPrep_checkpoint_exact d junk)

noncomputable def rawCompilerCheckpoint {k : Nat} (D : TM k) (junk : List Bool) :=
  let M := nativePackedCompilerTM D
  M.descCfg (nativeCompilerCheckpoint D M.descOfTM junk)

/-- General stock exact transport avoids unfolding the finite state type
of the concrete compound native compiler during elaboration. -/
private theorem raw_run {M : TM 1} {x : List Bool}
    {t : Nat} {c : Cfg 1 M.Q} (h : M.reachesIn t (M.initCfg x) c) :
    M.descOfTM.toTM.reachesIn t (M.descOfTM.toTM.initCfg x) (M.descCfg c) := by
  rw [← M.descOfTM_initCfg]
  exact M.descOfTM_reachesIn h

theorem rawCompiler_checkpoint_run {k : Nat} (D : TM k) (junk : List Bool) :
    let M := nativePackedCompilerTM D
    let d := encodeDesc M.descOfTM
    let x := d ++ junk
    M.descOfTM.toTM.reachesIn
      (nativePackedPrepCost d.length x.length x.length.bits.length)
      (M.descOfTM.toTM.initCfg x) (rawCompilerCheckpoint D junk) :=
  raw_run (nativeCompiler_checkpoint_exact D (nativePackedCompilerTM D).descOfTM junk)

private theorem raw_state_eq {M : TM 1} {c cf : Cfg 1 M.Q}
    (h : c.state = cf.state) : (M.descCfg c).state = (M.descCfg cf).state := by
  cases c with
  | mk q i w o =>
    cases cf with
    | mk q' i' w' o' =>
      change q = q' at h
      subst q'
      rfl

/-- Independent of the numeric state labels chosen by the raw encoder, the
zero-padding probe recovers exactly the raw state needed on every pad. -/
theorem rawCompiler_checkpoint_state {k : Nat} (D : TM k) (junk : List Bool) :
    (rawCompilerCheckpoint D junk).state = (rawCompilerCheckpoint D []).state := by
  unfold rawCompilerCheckpoint TM.descCfg nativeCompilerCheckpoint phase1Wrap prepCheckpoint
  rfl

theorem rawCompiler_zero_probe {k : Nat} (D : TM k) :
    let M := nativePackedCompilerTM D
    let d := encodeDesc M.descOfTM
    M.descOfTM.toTM.reachesIn
      (nativePackedPrepCost d.length d.length d.length.bits.length)
      (M.descOfTM.toTM.initCfg d) (rawCompilerCheckpoint D []) := by
  have h := rawCompiler_checkpoint_run D []
  dsimp only at h
  rw [List.append_nil] at h
  exact h

theorem rawCompiler_checkpoint_heads {k : Nat} (D : TM k) (junk : List Bool) :
    let d := encodeDesc (nativePackedCompilerTM D).descOfTM
    let n := (d ++ junk).length
    let c := rawCompilerCheckpoint D junk
    c.input.head = d.length+1 ∧ c.input.StartInvariant ∧
      (c.work 0).head = n.bits.length+1 ∧
      c.output.head = (pair d n.bits).length+1 := by
  refine ⟨rfl,?_,rfl,rfl⟩
  let M := nativePackedCompilerTM D
  let x := encodeDesc M.descOfTM ++ junk
  change (Tape.init (x.map Γ.ofBool)).StartInvariant
  exact Tape.StartInvariant.init_ofBool x

/-- The raw descriptor can resume at the recovered checkpoint and reach
the real verdict in only the short charged residual; no long prep clock
appears in that residual's step bound. -/
theorem rawCompiler_checkpoint_residual {k : Nat} (D : TM k) (junk : List Bool)
    {T : Nat} {cf : Cfg k D.Q}
    (hr :
      let M := nativePackedCompilerTM D
      let d := encodeDesc M.descOfTM
      D.reachesIn T (D.initCfg (pair d (d ++ junk).length.bits)) cf)
    (hh : D.halted cf) :
    let M := nativePackedCompilerTM D
    let d := encodeDesc M.descOfTM
    let n := (d ++ junk).length
    let raw := M.descOfTM.toTM
    ∃ u ≤ 1 + nativePackedTailCost n.bits.length (pair d n.bits).length k T,
      ∃ f, raw.reachesIn u (rawCompilerCheckpoint D junk) f ∧ raw.halted f ∧
        (f.output.cells 1 = Γ.one ↔ cf.output.cells 1 = Γ.one) := by
  dsimp only
  let M := nativePackedCompilerTM D
  let d := encodeDesc M.descOfTM
  let x := d ++ junk
  let b := nativePackedPrepCost d.length x.length x.length.bits.length
  let s := nativePackedTailCost x.length.bits.length (pair d x.length.bits).length k T
  obtain ⟨t,ht,f,hrun,hhalt,hverdict,_⟩ := nativePackedCompiler_run D M.descOfTM junk hr hh
  have ht' : t ≤ b+1+s := ht
  have hprep : M.reachesIn b (M.initCfg x) (nativeCompilerCheckpoint D M.descOfTM junk) :=
    nativeCompiler_checkpoint_exact D M.descOfTM junk
  have hb : b ≤ t := M.reachesIn_le_halt hprep hrun hhalt
  obtain ⟨c,hc,hrc⟩ := reachesIn_prefix_internal hrun hb
  have he : nativeCompilerCheckpoint D M.descOfTM junk = c :=
    TM.reachesIn_right_unique hprep hc
  rw [← he] at hrc
  refine ⟨t-b,?_,M.descCfg f,M.descOfTM_reachesIn hrc,
    (M.descOfTM_halted f).mpr hhalt,hverdict⟩
  change t-b ≤ 1+s
  omega

#print axioms rawCompiler_checkpoint_residual
#print axioms rawCompiler_checkpoint_run
#print axioms rawCompiler_checkpoint_state
#print axioms rawCompiler_zero_probe
#print axioms rawCompiler_checkpoint_heads
#print axioms nativeCompiler_checkpoint_exact
#print axioms nativePacketPrep_checkpoint_exact
#print axioms stockInputRewind_exact
end PNPBlueprint.FixedAlternation
