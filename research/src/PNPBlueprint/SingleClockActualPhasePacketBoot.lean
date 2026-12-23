import PNPBlueprint.SingleClockActualPhaseMeteredWord
import Complexitylib.Models.TuringMachine.Combinators.Internal.Retarget
import Complexitylib.Classes.P.Unary
import Complexitylib.Models.TuringMachine.Subroutines.PairSplit
import Complexitylib.Models.TuringMachine.Subroutines.ParkRewind

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

private def unparkDir (keep : Bool) (g : Γ) : Dir3 :=
  if g = .start then .right else if keep then .stay else .left

def startParkedMeter {n : Nat} (M : TM n) (fuelIdx : Fin n) : TM n where
  Q := Unit ⊕ M.Q
  qstart := .inl ()
  qhalt := .inr M.qhalt
  δ := fun q i w o => match q with
    | .inl _ =>
      (.inr M.qstart, fun j => readBackWrite (w j), readBackWrite o,
        idleDir i, fun j => unparkDir (j == fuelIdx) (w j), unparkDir false o)
    | .inr q =>
      let d := M.δ q i w o
      (.inr d.1,d.2)
  δ_right_of_start := by
    intro q i w o
    cases q with
    | inl _ => exact ⟨idleDir_right_of_start,fun _ h => by simp [unparkDir,h],fun h => by simp [unparkDir,h]⟩
    | inr q => exact M.δ_right_of_start q i w o

def startParkedMeterWrap {n : Nat} {M : TM n} (fuelIdx : Fin n) (c : Cfg n M.Q) :
    Cfg n (startParkedMeter M fuelIdx).Q :=
  ⟨.inr c.state,c.input,c.work,c.output⟩

private theorem startParkedMeterWrap_step {n : Nat} (M : TM n) (fuelIdx : Fin n)
    {c f : Cfg n M.Q} (h : M.step c = some f) :
    (startParkedMeter M fuelIdx).step (startParkedMeterWrap fuelIdx c) =
      some (startParkedMeterWrap fuelIdx f) := by
  have hn := TM.state_ne_qhalt_of_step h
  simp only [TM.step,hn,if_false,Option.some.injEq] at h
  subst f
  simp [TM.step,startParkedMeterWrap,startParkedMeter,hn]

theorem startParkedMeter_replay {n t : Nat} (M : TM n) (fuelIdx : Fin n)
    {c f : Cfg n M.Q} (h : M.reachesIn t c f) :
    (startParkedMeter M fuelIdx).reachesIn t
      (startParkedMeterWrap fuelIdx c) (startParkedMeterWrap fuelIdx f) :=
  TM.reachesIn_map (tm' := startParkedMeter M fuelIdx) (startParkedMeterWrap fuelIdx)
    (fun _ _ => startParkedMeterWrap_step M fuelIdx) h


private theorem unparkNoWrite (t : Tape) (hb : t.head = 1)
    (hm : t.StartInvariant) (keep : Bool) :
    t.writeAndMove (readBackWrite t.read) (unparkDir keep t.read) =
      {t with head := if keep then 1 else 0} := by
  have hne : t.read ≠ Γ.start := by
    change t.cells t.head ≠ Γ.start
    rw [hb]
    exact hm.2 1 le_rfl
  rw [Tape.writeAndMove,write_readBack t hne]
  cases keep <;> cases t <;> simp_all [unparkDir,Tape.move]

private theorem unparkIdleInput (t : Tape) (hp : Parked t) :
    t.move (idleDir t.read) = t := by
  rw [idleDir,if_neg hp.read_ne_start]
  cases t <;> rfl

def parkForMeter {n : Nat} {M : TM n} (f : Fin n) (c : Cfg n M.Q) :
    Cfg n (startParkedMeter M f).Q :=
  ⟨.inl (), c.input,fun j => {(c.work j) with head := 1},{c.output with head := 1}⟩

theorem startParkedMeter_launch {n : Nat} (M : TM n) (fuelIdx : Fin n)
    (c : Cfg n M.Q) (hq : c.state = M.qstart)
    (hin : Parked c.input)
    (hw : ∀ j, (c.work j).StartInvariant)
    (hwo : ∀ j, (c.work j).head = if j = fuelIdx then 1 else 0)
    (ho : c.output.StartInvariant) (ho0 : c.output.head = 0) :
    (startParkedMeter M fuelIdx).step (parkForMeter fuelIdx c) =
      some (startParkedMeterWrap fuelIdx c) := by
  simp only [TM.step,startParkedMeter,parkForMeter,Sum.inl_ne_inr,if_false,Option.some.injEq]
  apply congrArg some
  apply Cfg.ext
  · simp [startParkedMeterWrap,hq]
  · exact unparkIdleInput _ hin
  · funext j
    let a : Tape := {head := 1,cells := (c.work j).cells}
    change a.writeAndMove (readBackWrite a.read) (unparkDir (j == fuelIdx) a.read) = c.work j
    have inv : a.StartInvariant := hw j
    rw [unparkNoWrite a rfl inv]
    change ({c.work j with head := if (j == fuelIdx) = true then 1 else 0} : Tape) = c.work j
    have he : (if (j == fuelIdx) = true then 1 else (0 : Nat)) = (c.work j).head := by simpa using (hwo j).symm
    exact congrArg (fun h => ({head := h,cells := (c.work j).cells} : Tape)) he
  · let a : Tape := {head := 1,cells := c.output.cells}
    change a.writeAndMove (readBackWrite a.read) (unparkDir false a.read) = c.output
    have inv : a.StartInvariant := ho
    rw [unparkNoWrite a rfl inv]
    change ({c.output with head := 0} : Tape) = c.output
    exact congrArg (fun h => ({head := h,cells := c.output.cells} : Tape)) ho0.symm

def phaseBootPacket (u : List Bool) : List Bool :=
  pair (pair u u) (List.replicate (phaseProbeCap u) true)

theorem phaseBootPacket_mem_FP : phaseBootPacket ∈ FP := by
  have hd : (fun u : List Bool => u) ∈ FP := id_mem_FP
  have hc : UnaryFn phaseProbeCap :=
    (UnaryFn.const 6000).mul (((UnaryFn.length hd).add (UnaryFn.const 1)).pow_const 4)
  exact Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP hd hd) hc


def phaseVirtualMeter : TM 12 :=
  startParkedMeter (retargetInput (meterFixedTM actualPhaseOutTM)) ⟨10,by decide⟩

abbrev phasePreparedCfg (desc : List Bool) :=
  meterCfg (actualPhaseOutTM.initCfg (pair desc desc)) (phaseProbeFuel desc)

theorem phaseVirtualMeter_run (desc : List Bool) (real : Tape) (hreal : Parked real) :
    let M := meterFixedTM actualPhaseOutTM
    let c := retargetWrap M real (phasePreparedCfg desc)
    ∃ t ≤ phaseProbeCap desc+2, ∃ out,
      phaseVirtualMeter.reachesIn t (parkForMeter ⟨10,by decide⟩ c) out ∧
      phaseVirtualMeter.halted out ∧ out.output.HasOutput (actualMeteredPhaseWord desc) := by
  dsimp only
  let M := meterFixedTM actualPhaseOutTM
  let c := phasePreparedCfg desc
  have hi : c.input.StartInvariant := Tape.StartInvariant.init_ofBool _
  have ho : c.output.StartInvariant := Tape.StartInvariant.init_ofBool []
  have hw (i : Fin 11) : (c.work i).StartInvariant := by
    unfold c phasePreparedCfg meterCfg
    dsimp only
    split
    · exact Tape.StartInvariant.init_ofBool []
    · unfold phaseProbeFuel
      have hh : List.replicate (phaseProbeCap desc) Γ.one =
          (List.replicate (phaseProbeCap desc) true).map Γ.ofBool := by simp [Γ.ofBool]
      rw [hh]
      exact (Tape.StartInvariant.init_ofBool _).move .right
  obtain ⟨t,ht,f,hr,hH,hO⟩ := actualMeteredPhaseWord_spec desc
  have hr' : M.reachesIn t c f := hr
  obtain ⟨real',hvr⟩ := retargetInput_reachesIn_of_reachesIn M hr' hi hw ho real
  have hwp (i : Fin 12) : ((retargetWrap M real c).work i).StartInvariant := by
    unfold retargetWrap
    dsimp only
    split
    · exact hw _
    · exact hi
  have hhead (i : Fin 12) : ((retargetWrap M real c).work i).head =
      if i = (⟨10,by decide⟩ : Fin 12) then 1 else 0 := by
    change (if h : i.val < 11 then c.work ⟨i.val,h⟩ else c.input).head = _
    have he : i = (⟨10,by decide⟩ : Fin 12) ↔ i.val = 10 := by simp [Fin.ext_iff]
    rw [if_congr he rfl rfl]
    split
    · unfold c phasePreparedCfg meterCfg
      dsimp only
      split
      · rw [if_neg (by omega)]
        rfl
      · rw [if_pos (by omega)]
        rfl
    · rw [if_neg (by omega)]
      rfl
  have launch := startParkedMeter_launch (retargetInput M) ⟨10,by decide⟩
    (retargetWrap M real c) rfl hreal hwp hhead ho rfl
  have run := startParkedMeter_replay (retargetInput M) ⟨10,by decide⟩ hvr
  refine ⟨t+1,by omega,_,.step launch run,?_,hO⟩
  change Sum.inr f.state = (Sum.inr M.qhalt : Unit ⊕ M.Q)
  exact congrArg Sum.inr hH

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def phaseBootInputIdx : Fin 12 := ⟨11,by decide⟩
def phaseBootFuelIdx : Fin 12 := ⟨10,by decide⟩
private theorem phaseBoot_indices_ne : phaseBootInputIdx ≠ phaseBootFuelIdx := by decide

def phasePacketPrepTM : TM 12 :=
  seqTM (pairSplitCoreTM phaseBootInputIdx phaseBootFuelIdx)
    (parkRewindWorkTM [phaseBootInputIdx,phaseBootFuelIdx])

private theorem initCells_of_marked_span (w : List Bool) (t : Tape)
    (h0 : t.cells 0 = .start)
    (hi : ∀ i, (h : i < w.length) → t.cells (i+1) = Γ.ofBool (w[i]'h))
    (hb : ∀ i, w.length ≤ i → t.cells (i+1) = .blank) :
    t.cells = (Tape.init (w.map Γ.ofBool)).cells := by
  funext i
  cases i with
  | zero => simpa using h0
  | succ i =>
    rw [Tape.init_cells_succ]
    by_cases h : i < w.length
    · simpa [List.getElem?_eq_getElem, h] using hi i h
    · simpa [List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt h)] using hb i (by omega)

theorem phasePacketPrep_run (desc : List Bool) :
    ∃ t ≤ 8*(phaseBootPacket desc).length+40, ∃ out,
      phasePacketPrepTM.reachesIn t (phasePacketPrepTM.initCfg (phaseBootPacket desc)) out ∧
      phasePacketPrepTM.halted out ∧ Parked out.input ∧
      out.work = (parkForMeter phaseBootFuelIdx
        (retargetWrap (meterFixedTM actualPhaseOutTM) out.input (phasePreparedCfg desc))).work ∧
      out.output = (parkForMeter phaseBootFuelIdx
        (retargetWrap (meterFixedTM actualPhaseOutTM) out.input (phasePreparedCfg desc))).output := by
  let x := pair desc desc
  let y := List.replicate (phaseProbeCap desc) true
  let A := pairSplitCoreTM phaseBootInputIdx phaseBootFuelIdx
  let B := parkRewindWorkTM [phaseBootInputIdx,phaseBootFuelIdx]
  have np : [phaseBootInputIdx,phaseBootFuelIdx].Nodup := by simp [phaseBoot_indices_ne]
  obtain ⟨c,hr,hh,hi,hiC,hxH,hx0,hxD,hxZ,hyH,hy0,hyD,hyZ,hw,ho⟩ :=
    pairSplitCoreTM_reachesIn_initCfg _ _ phaseBoot_indices_ne x y
  have hx := initCells_of_marked_span x _ hx0 hxD hxZ
  have hy := initCells_of_marked_span y _ hy0 hyD hyZ
  have iPark : Parked c.input := by
    refine ⟨by omega,?_⟩
    intro j hj
    rw [hiC]
    exact (Tape.StartInvariant.init_ofBool _).2 _ hj
  have wI (i : Fin 12) : (c.work i).StartInvariant := by
    by_cases hX : i = phaseBootInputIdx
    · subst i; exact ⟨hx0,fun j hj => by rw [hx]; exact (Tape.StartInvariant.init_ofBool _).2 _ hj⟩
    by_cases hY : i = phaseBootFuelIdx
    · subst i; exact ⟨hy0,fun j hj => by rw [hy]; exact (Tape.StartInvariant.init_ofBool _).2 _ hj⟩
    rw [hw i hX hY]
    exact (Tape.StartInvariant.init_ofBool []).move _
  have oI : c.output.StartInvariant := by
    rw [ho]
    exact (Tape.StartInvariant.init_ofBool []).move _
  have oP : Parked c.output := by
    refine ⟨?_,oI.2⟩
    simp [ho,Tape.move,Tape.init]
  have wP (i : Fin 12) : Parked (c.work i) := by
    refine ⟨?_,(wI i).2⟩
    by_cases hX : i = phaseBootInputIdx
    · subst i; omega
    by_cases hY : i = phaseBootFuelIdx
    · subst i; omega
    simp [hw i hX hY,Tape.move,Tape.init]
  let bound := (pair x y).length+1
  have bl : (pair x y).length = 2*x.length+2+y.length := pair_length _ _
  have wt : ∀ i ∈ [phaseBootInputIdx,phaseBootFuelIdx], (c.work i).head ≤ bound := by
    intro i hi'
    rcases (List.mem_cons.mp hi') with rfl|hmem
    · dsimp [bound]; omega
    have he := List.mem_singleton.mp hmem
    subst i
    dsimp [bound]; omega
  obtain ⟨d,t,hT,hreach,hhalt,hdi,hdw,hdo⟩ :=
    parkRewindWorkTM_hoareTime _ np bound (by dsimp [bound]; omega)
      c.input c.work c.output ⟨by rw [hiC]; rfl,iPark.2⟩ wI oI wt
      c.input c.work c.output ⟨rfl,rfl,rfl⟩
  have hReach : B.reachesIn t
      {state := B.qstart, input := transitionInput c.input,
       work := fun i => transitionTape (c.work i), output := transitionTape c.output} d := by
    rw [transitionInput_eq_self iPark.read_ne_start, transitionTape_eq_self oP.read_ne_start]
    simp only [transitionTape_eq_self (wP _).read_ne_start]
    exact hreach
  have h1 := seqTM_reachesIn_of_reachesIn A B hr hh hReach
  have hhalt' : (seqTM A B).halted (phase2Wrap A B d) := (phase2Wrap_halted_iff _ _ _).2 hhalt
  have hdp : Parked d.input := by
    rw [hdi]
    exact ⟨by simp [parkTape],iPark.2⟩
  refine ⟨pairSplitCoreTime x.length y.length + 1 + t,?_,_,h1,hhalt',hdp,?_,?_⟩
  · rw [pairSplitCoreTime_eq_pair_length]
    change (pair x y).length + 2 + 1 + t ≤ 8*(pair x y).length+40
    dsimp [bound] at hT
    omega
  · change d.work = _
    rw [hdw]
    funext i
    by_cases hX : i = phaseBootInputIdx
    · subst i
      simpa [parkForMeter,phaseBootInputIdx,phasePreparedCfg,retargetWrap,meterCfg,Tape.init] using hx
    by_cases hY : i = phaseBootFuelIdx
    · subst i
      simpa [parkForMeter,phaseBootFuelIdx,phasePreparedCfg,retargetWrap,meterCfg,phaseProbeFuel,y,Tape.move,Tape.init,Γ.ofBool] using hy
    have hLe : i.val < 10 := by
      have aa : i.val ≠ 11 := fun he => hX (Fin.ext he)
      have bb : i.val ≠ 10 := fun he => hY (Fin.ext he)
      omega
    have hI : i.val < 11 := by omega
    simp [hX,hY,hw i hX hY,parkForMeter,retargetWrap,phasePreparedCfg,meterCfg,hLe,hI,parkTape,Tape.move,Tape.init]
  · change d.output = _
    rw [hdo,ho]
    rfl


def phasePacketRunTM : TM 12 :=
  seqTM phasePacketPrepTM phaseVirtualMeter

theorem phasePacketRun_exact (desc : List Bool) :
    ∃ (f : Cfg 12 phasePacketRunTM.Q) (t : Nat), t ≤ 10*(phaseBootPacket desc).length+50 ∧
      phasePacketRunTM.reachesIn t (phasePacketRunTM.initCfg (phaseBootPacket desc)) f ∧
      phasePacketRunTM.halted f ∧ f.output.HasOutput (actualMeteredPhaseWord desc) := by
  obtain ⟨tp,hp,p,hpr,hph,hI,hW,hO⟩ := phasePacketPrep_run desc
  obtain ⟨tv,hv,v,hvr,hvh,hout⟩ := phaseVirtualMeter_run desc p.input hI
  have hWP (i : Fin 12) : Parked (p.work i) := by
    rw [hW]
    refine ⟨le_rfl,?_⟩
    intro j hj
    show ((retargetWrap (meterFixedTM actualPhaseOutTM) p.input (phasePreparedCfg desc)).work i).cells j ≠ Γ.start
    unfold retargetWrap phasePreparedCfg meterCfg
    dsimp only
    split
    · split
      · exact (Tape.StartInvariant.init_ofBool []).2 j hj
      · have eq : List.replicate (phaseProbeCap desc) Γ.one =
            (List.replicate (phaseProbeCap desc) true).map Γ.ofBool := by simp [Γ.ofBool]
        simp only [phaseProbeFuel,eq]
        exact ((Tape.StartInvariant.init_ofBool _).move .right).2 j hj
    · exact (Tape.StartInvariant.init_ofBool _).2 j hj
  have hOP : Parked p.output := by
    rw [hO]
    exact ⟨le_rfl,(Tape.StartInvariant.init_ofBool []).2⟩
  have hvr' : phaseVirtualMeter.reachesIn tv
      {state := phaseVirtualMeter.qstart, input := transitionInput p.input,
       work := fun i => transitionTape (p.work i), output := transitionTape p.output} v := by
    rw [transitionInput_eq_self hI.read_ne_start,transitionTape_eq_self hOP.read_ne_start]
    simp only [transitionTape_eq_self (hWP _).read_ne_start]
    rw [hW,hO]
    exact hvr
  have hh : phaseProbeCap desc ≤ (phaseBootPacket desc).length := by
    simp [phaseBootPacket,pair_length]
  exact ⟨phase2Wrap phasePacketPrepTM phaseVirtualMeter v,tp+1+tv,by omega,
    seqTM_reachesIn_of_reachesIn _ _ hpr hph hvr',
    (phase2Wrap_halted_iff _ _ _).2 hvh,hout⟩

end PNPBlueprint.FixedAlternation.NativeSafety
