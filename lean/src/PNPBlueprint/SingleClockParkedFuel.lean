import PNPBlueprint.SingleClockExactFuel

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

/-- The already-parked emulator of the first real native transition. It
starts from the fixed ghost marker reads, but only when all physical
tapes already contain precisely their real, parked values. No duplicate
stream or unchecked probe state is supplied. -/
def warmTickFuelTM (M : TM 1) : TM 2 where
  Q := Option M.Q
  qstart := none
  qhalt := some M.qhalt
  δ := fun q si sw so =>
    match q with
    | none =>
      (some (M.δ M.qstart .start (fun _ => .start) .start).1,
        fun i => if i = 0 then readBackWrite (sw i) else .one,
        readBackWrite so,idleDir si,
        fun i => if i = 0 then idleDir (sw i) else .right,idleDir so)
    | some q =>
      let a := (tickFuelTM M).δ q si sw so
      (some a.1,a.2)
  δ_right_of_start := by
    intro q si sw so
    cases q with
    | none =>
      refine ⟨idleDir_right_of_start,fun i hi => ?_,idleDir_right_of_start⟩
      by_cases h : i = 0
      · simpa [h] using idleDir_right_of_start hi
      · simp [h]
    | some q => exact (tickFuelTM M).δ_right_of_start q si sw so

def warmLift (M : TM 1) (c : Cfg 2 (tickFuelTM M).Q) : Cfg 2 (warmTickFuelTM M).Q :=
  ⟨some c.state,c.input,c.work,c.output⟩

def warmStart (M : TM 1) (x : List Bool) : Cfg 2 (warmTickFuelTM M).Q :=
  ⟨none,(Tape.init (x.map Γ.ofBool)).move .right,
    fun _ => (Tape.init []).move .right,(Tape.init []).move .right⟩

theorem warmTickFuel_step_lift {M : TM 1} {c p : Cfg 2 (tickFuelTM M).Q}
    (h : (tickFuelTM M).step c = some p) :
    (warmTickFuelTM M).step (warmLift M c) = some (warmLift M p) := by
  have hn := (tickFuelTM M).state_ne_qhalt_of_step h
  simp only [TM.step,if_neg hn,Option.some.injEq] at h
  subst p
  change c.state ≠ M.qhalt at hn
  have hn' : ¬ some c.state = some M.qhalt := fun h => hn (Option.some.inj h)
  rw [TM.step]
  have hnone : ¬ (warmLift M c).state = (warmTickFuelTM M).qhalt := hn'
  rw [if_neg hnone]
  rfl

private theorem warmTape_init_step (b : List Bool) :
    ((Tape.init (b.map Γ.ofBool)).move Dir3.right).writeAndMove
      (readBackWrite (((Tape.init (b.map Γ.ofBool)).move Dir3.right).read)).toΓ
      (idleDir (((Tape.init (b.map Γ.ofBool)).move Dir3.right).read)) =
      (Tape.init (b.map Γ.ofBool)).move Dir3.right := by
  let t := (Tape.init (b.map Γ.ofBool)).move Dir3.right
  have h : t.read ≠ Γ.start := Tape.init_ofBool_move_right_read_ne_start b
  change t.writeAndMove (readBackWrite t.read).toΓ (idleDir t.read) = t
  rw [writeAndMove_readBack t h]
  rw [show idleDir t.read = .stay by simp [idleDir,h]]
  cases t
  rfl

/-- A real first transition at the markers is emulated on already parked
tapes; exactly one fuel mark is written during the emulated transition.
This is what lets a normal seqTM handoff avoid resetting marker heads. -/
theorem warmTickFuel_step_initial {M : TM 1} {x : List Bool}
    {p : Cfg 1 M.Q} (h : M.step (M.initCfg x) = some p) :
    (warmTickFuelTM M).step (warmStart M x) =
      some (warmLift M (tickFuelCfg M p 1)) := by
  let q := M.δ M.qstart .start (fun _ => .start) .start
  have hn := M.state_ne_qhalt_of_step h
  have hI : (M.initCfg x).input.read = Γ.start := rfl
  have hW : (fun i => ((M.initCfg x).work i).read) = fun _ => Γ.start := rfl
  have hO : (M.initCfg x).output.read = Γ.start := rfl
  have hδ := M.δ_right_of_start M.qstart .start (fun _ => .start) .start
  have hi : q.2.2.2.1 = .right := hδ.1 rfl
  have hw (i : Fin 1) : q.2.2.2.2.1 i = .right := hδ.2.1 i rfl
  have ho : q.2.2.2.2.2 = .right := hδ.2.2 rfl
  simp only [TM.step,if_neg hn,hI,hW,hO,Option.some.injEq] at h
  have hp : p = ⟨q.1,(Tape.init (x.map Γ.ofBool)).move .right,
       (fun _ => (Tape.init []).move .right),(Tape.init []).move .right⟩ := by
    rw [← h]
    change (⟨q.1,(Tape.init (x.map Γ.ofBool)).move q.2.2.2.1,
      (fun i => (Tape.init []).writeAndMove (q.2.1 i).toΓ (q.2.2.2.2.1 i)),
      (Tape.init []).writeAndMove q.2.2.1.toΓ q.2.2.2.2.2⟩ : Cfg 1 M.Q) = _
    simp [hi,hw,ho,Tape.writeAndMove,Tape.write,Tape.init]
  rw [hp]
  have hnone : (none : Option M.Q) ≠ some M.qhalt := by simp
  simp only [TM.step,warmTickFuelTM,warmStart,warmLift,tickFuelCfg,
    if_neg hnone,Option.some.injEq, Cfg.mk.injEq]
  refine ⟨rfl,?_,?_,?_⟩
  · let I := (Tape.init (x.map Γ.ofBool)).move Dir3.right
    change I.move (idleDir I.read) = I
    have hne : I.read ≠ .start := Tape.init_ofBool_move_right_read_ne_start x
    rw [show idleDir I.read = .stay by simp [idleDir,hne]]
    rfl
  · funext i
    by_cases he : i = 0
    · subst i
      simpa using warmTape_init_step []
    · simp only [if_neg he]
      have hc : ((Tape.init []).move Dir3.right) = fuelFront 0 := Tape.init_move_right_eq_regT_zero
      rw [hc]
      apply Tape.ext
      · rfl
      · simpa [fuelFront,Tape.writeAndMove,Tape.write,Tape.move] using regCells_update_succ 0
  · simpa using warmTape_init_step []

theorem warmTickFuel_run {M : TM 1} {x : List Bool} {t : Nat} {f : Cfg 1 M.Q}
    (h : M.reachesIn (t+1) (M.initCfg x) f) :
    (warmTickFuelTM M).reachesIn (t+1) (warmStart M x) (warmLift M (tickFuelCfg M f (t+1))) := by
  cases h with
  | step hs hr =>
    have hstamp := tickFuel_run hr 1
    have hl := reachesIn_map (tm' := warmTickFuelTM M) (warmLift M) (fun _ _ => warmTickFuel_step_lift) hstamp
    simpa only [Nat.add_comm 1 t] using TM.reachesIn.step (warmTickFuel_step_initial hs) hl

#print axioms warmTickFuel_step_initial
#print axioms warmTickFuel_run

/-- Actual marker-normal starter and unary-register park, from the
ordinary started data tape; the fuel scratch and work scratch are blank. -/
def warmLiteralFuelTM : TM 2 :=
  seqTM (warmTickFuelTM nativePacketPrepTM) (rewindWorkTM (1 : Fin 2))

def literalFuel (d : TMDesc) : Nat :=
  let n := (encodeDesc d).length
  nativePackedPrepCost n n n.bits.length

def startedBitsTape (x : List Bool) : Tape :=
  (Tape.init (x.map Γ.ofBool)).move .right

def fuelWarmPre (d : TMDesc) : TM.TapePred 2 := fun input work out =>
  input = startedBitsTape (encodeDesc d) ∧
  (∀ i, work i = startedBitsTape []) ∧ out = startedBitsTape []

def fuelWarmPost (d : TMDesc) : TM.TapePred 2 := fun input work out =>
  input = (prepCheckpoint (d:=d) []).input ∧
  work 0 = (prepCheckpoint (d:=d) []).work 0 ∧
  work 1 = regTape (literalFuel d) ∧ out = (prepCheckpoint (d:=d) []).output

set_option maxHeartbeats 1400000 in
theorem warmLiteralFuel_hoare (d : TMDesc) :
    warmLiteralFuelTM.HoareTime (fuelWarmPre d) (fuelWarmPost d) (2*(literalFuel d)+4) := by
  let x := encodeDesc d
  let V := literalFuel d
  let p := prepCheckpoint (d := d) []
  let f := warmLift nativePacketPrepTM (tickFuelCfg nativePacketPrepTM p V)
  have hV : 0 < V := by
    dsimp only [V,literalFuel,nativePackedPrepCost]
    omega
  have hstart : (warmTickFuelTM nativePacketPrepTM).reachesIn V
      (warmStart nativePacketPrepTM x) f := by
    have h := nativePacketPrep_checkpoint_exact d []
    simp only [List.append_nil] at h
    change nativePacketPrepTM.reachesIn V (nativePacketPrepTM.initCfg x) p at h
    let j := V-1
    have hj : j+1=V := by dsimp only [j]; omega
    have hjrun : nativePacketPrepTM.reachesIn (j+1) (nativePacketPrepTM.initCfg x) p :=
      hj.symm ▸ h
    have hh := warmTickFuel_run hjrun
    rw [hj] at hh
    exact hh
  have hf : (warmTickFuelTM nativePacketPrepTM).halted f := rfl
  have clockAtOne (M : TM 1) (q : Cfg 1 M.Q) (v : Nat) :
      (warmLift M (tickFuelCfg M q v)).work 1 = fuelFront v := by simp [warmLift,tickFuelCfg]
  have hc : f.work 1 = fuelFront V := clockAtOne _ _ _
  have hi : f.input.read ≠ Γ.start :=
    (Tape.StartInvariant.init_ofBool (x++[])).2 (x.length+1) (by omega)
  have hw : (f.work 0).read ≠ Γ.start ∧ 1 ≤ (f.work 0).head := by
    let b := (x++[]).length.bits
    change (Tape.init (b.map Γ.ofBool)).cells (b.length+1) ≠ Γ.start ∧ 1 ≤ b.length+1
    exact ⟨(Tape.StartInvariant.init_ofBool b).2 (b.length+1) (by omega),by omega⟩
  have ho : f.output.read ≠ Γ.start ∧ 1 ≤ f.output.head := by
    let b := pair x (x++[]).length.bits
    change (Tape.init (b.map Γ.ofBool)).cells (b.length+1) ≠ Γ.start ∧ 1 ≤ b.length+1
    exact ⟨(Tape.StartInvariant.init_ofBool b).2 (b.length+1) (by omega),by omega⟩
  obtain ⟨c,t,ht,h,hhalt,hI,hW,hO,hF⟩ := rewind_after_stamped hstart hf hc hi hw ho
  rintro inp work out ⟨hii,hww,hoo⟩
  have hew : work = fun _ => startedBitsTape [] := funext hww
  subst inp; subst work; subst out
  exact ⟨c,t,ht,h,hhalt,hI,hW,hF,hO⟩

/-- Physical three-work-tape retargeted stage. The only source for the
simulated short input d is the pre-existing actual tape 2. -/
def retargetLiteralFuelTM : TM 3 := retargetInput warmLiteralFuelTM

def retargetLiteralFuelPre (d : TMDesc) : TM.TapePred 3 := fun _ work out =>
  work 2 = startedBitsTape (encodeDesc d) ∧ work 0 = startedBitsTape [] ∧
  work 1 = startedBitsTape [] ∧ out = startedBitsTape []

def retargetLiteralFuelPost (d : TMDesc) : TM.TapePred 3 := fun _ work out =>
  work 2 = (prepCheckpoint (d:=d) []).input ∧
  work 0 = (prepCheckpoint (d:=d) []).work 0 ∧
  work 1 = regTape (literalFuel d) ∧ out = (prepCheckpoint (d:=d) []).output

theorem retargetLiteralFuel_hoare (d : TMDesc) :
    retargetLiteralFuelTM.HoareTime (retargetLiteralFuelPre d) (retargetLiteralFuelPost d)
      (2*literalFuel d+4) := by
  have h := retargetInput_hoareTime warmLiteralFuelTM (warmLiteralFuel_hoare d)
    (by rintro inp work out ⟨rfl,_,_⟩; exact Tape.StartInvariant.init_ofBool _)
    (by rintro inp work out ⟨_,h,_⟩ i; rw [h i]; exact Tape.StartInvariant.init_ofBool [])
    (by rintro inp work out ⟨_,_,rfl⟩; exact Tape.StartInvariant.init_ofBool [])
  refine h.consequence ?_ ?_ le_rfl
  · rintro inp work out ⟨hx,h0,h1,ho⟩
    refine ⟨hx,?_,ho⟩
    intro i; fin_cases i
    · exact h0
    · exact h1
  · rintro inp work out ⟨vin,iw,⟨hi,h0,h1,ho⟩,hW,hV⟩
    exact ⟨hV.trans hi,(hW 0).trans h0,(hW 1).trans h1,ho⟩

#print axioms warmLiteralFuel_hoare
#print axioms retargetLiteralFuel_hoare


theorem retargetInput_keeps_real_input {k : Nat} (M : TM k)
    {c f : Cfg (k+1) (retargetInput M).Q} {t : Nat}
    (hr : (retargetInput M).reachesIn t c f) (hi : c.input.read ≠ Γ.start) :
    f.input = c.input := by
  induction hr with
  | zero => rfl
  | @step c mid s f hs _ ih =>
    have hn := (retargetInput M).state_ne_qhalt_of_step hs
    simp only [TM.step,if_neg hn,Option.some.injEq] at hs
    have he : mid.input = c.input := by
      rw [← hs]
      change c.input.move (idleDir c.input.read) = c.input
      rw [show idleDir c.input.read = .stay by simp [idleDir,hi]]
      cases c.input
      rfl
    exact (ih (he.symm ▸ hi)).trans he

theorem retargetLiteralFuel_keeps_real (d : TMDesc) (I : Tape) (hi : I.read ≠ Γ.start) :
    retargetLiteralFuelTM.HoareTime
      (fun inp work out => inp = I ∧ retargetLiteralFuelPre d inp work out)
      (fun inp work out => inp = I ∧ retargetLiteralFuelPost d inp work out)
      (2*literalFuel d+4) := by
  rintro inp work out ⟨hi0,h⟩
  obtain ⟨q,t,ht,hr,hh,hq⟩ := retargetLiteralFuel_hoare d inp work out h
  exact ⟨q,t,ht,hr,hh,(retargetInput_keeps_real_input warmLiteralFuelTM hr (hi0.symm ▸ hi)).trans hi0,hq⟩

#print axioms retargetLiteralFuel_keeps_real

end PNPBlueprint.FixedAlternation.NativeSafety
