import PNPBlueprint.SingleClockNativePrefix
import PNPBlueprint.SingleClockCounterFrame
import Complexitylib.Models.TuringMachine.Subroutines.Internal
import Complexitylib.Models.TuringMachine.Hoare
import Complexitylib.Models.TuringMachine.Hoare.Safety

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM

def nativePacketPrepTM : TM 1 :=
  seqTM (binaryLengthTM 0) (seqTM rewindInputTM (seqTM nativePrefixEmitTM appendWorkTailTM))

private def freshP (x : List Bool) : Complexity.TapePred 1 := fun inp work out =>
  inp = Tape.init (x.map Γ.ofBool) ∧ work = (fun _ => Tape.init []) ∧ out = Tape.init []

private def countP (x : List Bool) : Complexity.TapePred 1 := fun inp work out =>
  inp.cells = (Tape.init (x.map Γ.ofBool)).cells ∧ inp.head = x.length + 1 ∧
  (work 0).HasBinaryNat x.length ∧ out = (Tape.init []).move .right

private def rewindP (x : List Bool) : Complexity.TapePred 1 := fun inp work out =>
  inp = (Tape.init (x.map Γ.ofBool)).move .right ∧
  (work 0).HasBinaryNat x.length ∧ out = (Tape.init []).move .right

private def prefixP (d : TMDesc) (junk : List Bool) : Complexity.TapePred 1 := fun inp work out =>
  inp.HasBinarySuffix junk ∧
  (work 0).HasBinaryNat (encodeDesc d ++ junk).length ∧
  out.HasBinaryPrefix (delimit (encodeDesc d))

private theorem slot_zero {α : Type} (work : Fin 1 → α) : (fun _ => work 0) = work :=
  funext fun i => by rw [Subsingleton.elim i 0]

private theorem nat_parked {t : Tape} {n : Nat} (h : t.HasBinaryNat n) : t.read ≠ Γ.start :=
  h.2.hasBinarySuffix.2.2.2 t.head h.2.hasBinarySuffix.1

private theorem countH (x : List Bool) :
    (binaryLengthTM (0 : Fin 1)).HoareTime (freshP x) (countP x) (binaryLengthTime x.length) := by
  intro inp work out h
  rcases h with ⟨rfl,rfl,rfl⟩
  obtain ⟨c, hr, hh, hi, hpos, hw, _, ho⟩ := binaryLengthTM_reachesIn_frame (0 : Fin 1) x
  exact ⟨c, _, le_rfl, hr, hh, hi, hpos, hw, ho⟩

private theorem rewindH (x : List Bool) :
    (rewindInputTM (n := 1)).HoareTime (countP x) (rewindP x) (x.length+3) := by
  let P : Complexity.TapePred 1 := fun inp work out =>
    inp.cells = (Tape.init (x.map Γ.ofBool)).cells ∧
    (work 0).HasBinaryNat x.length ∧ out = (Tape.init []).move .right
  have hh := rewindInputTM_hoareTime_frame (n := 1) (x.length + 1) (P := P) (by
    intro inp work out ip wp op h hcells _ hwork hout
    simpa [P, hcells, hwork, hout] using h)
  intro inp work out h
  obtain ⟨hic,hih,hw,ho⟩ := h
  have hiStart : inp.cells 0 = Γ.start := by rw [hic]; rfl
  have hiOther : ∀ j ≥ 1, inp.cells j ≠ Γ.start := by
    intro j hj; rw [hic]; exact Tape.init_ofBool_cells_ne_start x j hj
  have ho' : out.HasBinaryPrefix [] := ho ▸ Tape.init_nil_move_right_hasBinaryPrefix_nil
  have hwork : ∀ i, (work i).read ≠ Γ.start ∧ 1 ≤ (work i).head := by
    intro i
    rw [Subsingleton.elim i 0]
    exact ⟨nat_parked hw, by rw [hw.2.1]⟩
  obtain ⟨c,t,ht,hr,hhalt,hhead,hcells,hw',ho''⟩ := hh inp work out
    ⟨hiStart,hiOther,by omega,by rw [ho'.read_blank]; decide,
      by rw [ho'.1]; decide,hwork,hic,hw,ho⟩
  have hinput : c.input = (Tape.init (x.map Γ.ofBool)).move .right := by
    exact Tape.ext hhead hcells
  exact ⟨c,t,by omega,hr,hhalt,hinput,hw',ho''⟩

private theorem prefixH (d : TMDesc) (junk : List Bool) :
    nativePrefixEmitTM.HoareTime (rewindP (encodeDesc d ++ junk)) (prefixP d junk)
      (2*(encodeDesc d).length+2) := by
  intro inp work out h
  obtain ⟨hi,hw,ho⟩ := h
  have hi' : inp.HasBinarySuffix (encodeDesc d ++ junk) := by
    rw [hi]; exact Tape.init_move_right_hasBinarySuffix _
  have ho' : out.HasBinaryPrefix [] := by rw [ho]; exact Tape.init_nil_move_right_hasBinaryPrefix_nil
  obtain ⟨c,hr,hh,hj,_,_,hw',hp⟩ :=
    nativePrefixEmit_framed d junk [] inp (work 0) out hi' (nat_parked hw) ho'
  rw [slot_zero work] at hr
  exact ⟨c,_,le_rfl,hr,hh,hj,hw' ▸ hw,by simpa using hp⟩

private theorem tailH (d : TMDesc) (junk : List Bool) :
    appendWorkTailTM.HoareTime (prefixP d junk)
      (fun _ _ out => out.HasBinaryPrefix
        (pair (encodeDesc d) (encodeDesc d ++ junk).length.bits))
      ((encodeDesc d ++ junk).length.bits.length + 1) := by
  intro inp work out h
  obtain ⟨hi,hw,ho⟩ := h
  let s : Cfg 1 appendWorkTailTM.Q := ⟨false, inp, work, out⟩
  obtain ⟨c,hr,hh,_,_,hf⟩ := appendWorkTail_reaches _ _ s rfl
    (hi.2.2.2 inp.head hi.1) hw.2.hasBinarySuffix ho
  exact ⟨c,_,le_rfl,hr,hh,hf⟩

private theorem countId (x : List Bool) (inp work out) (h : countP x inp work out) :
    countP x (transitionInput inp) (fun i => transitionTape (work i)) (transitionTape out) := by
  obtain ⟨hic,hih,hw,ho⟩ := h
  have hin : inp.read ≠ Γ.start := by
    rw [Tape.read, hic, hih]; exact Tape.init_ofBool_cells_ne_start x _ (by omega)
  have hwork : ∀ i, (work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0]; exact nat_parked hw
  have ht := phaseTransition_eq_self_of_reads_ne_start hin hwork
      (out := out) (by rw [ho]; decide)
  rw [ht.1, ht.2.1, ht.2.2]
  exact ⟨hic,hih,hw,ho⟩

private theorem rewindId (x : List Bool) (inp work out) (h : rewindP x inp work out) :
    rewindP x (transitionInput inp) (fun i => transitionTape (work i)) (transitionTape out) := by
  obtain ⟨hi,hw,ho⟩ := h
  have hp : inp.HasBinarySuffix x := by rw [hi]; exact Tape.init_move_right_hasBinarySuffix x
  have hwork : ∀ i, (work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0]; exact nat_parked hw
  have ht := phaseTransition_eq_self_of_reads_ne_start (hp.2.2.2 inp.head hp.1) hwork
      (out := out) (by rw [ho]; decide)
  rw [ht.1, ht.2.1, ht.2.2]
  exact ⟨hi,hw,ho⟩

private theorem prefixId (d : TMDesc) (junk : List Bool) (inp work out)
    (h : prefixP d junk inp work out) :
    prefixP d junk (transitionInput inp) (fun i => transitionTape (work i)) (transitionTape out) := by
  obtain ⟨hi,hw,ho⟩ := h
  have hwork : ∀ i, (work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0]; exact nat_parked hw
  have ht := phaseTransition_eq_self_of_reads_ne_start (hi.2.2.2 inp.head hi.1) hwork
      (out := out) (by rw [ho.read_blank]; decide)
  rw [ht.1, ht.2.1, ht.2.2]
  exact ⟨hi,hw,ho⟩

/-- One actual one-work machine on a native prefix and an arbitrary suffix.
The input is scanned by the binary counter but not stored at full length. -/
theorem nativePacketPrep_hoare (d : TMDesc) (junk : List Bool) :
    let x := encodeDesc d ++ junk
    nativePacketPrepTM.HoareTime (freshP x)
      (fun _ _ out => out.HasBinaryPrefix (pair (encodeDesc d) x.length.bits))
      (binaryLengthTime x.length + 1 + (x.length+3 + 1 +
        (2*(encodeDesc d).length+2 + 1 + (x.length.bits.length+1)))) :=
  seqTM_hoareTime _ _ (countH _) (countId _)
    (seqTM_hoareTime _ _ (rewindH _) (rewindId _)
      (seqTM_hoareTime _ _ (prefixH d junk) (prefixId d junk) (tailH d junk)))

/-- The length counter is the only phase whose runtime depends on the
whole suffix and whose work head moves. Rewind leaves that tape parked.
For prefix and tail, the bound charges their entire short durations. -/
def nativePacketWorkBound (d : TMDesc) (junk : List Bool) : Nat :=
  let n := (encodeDesc d ++ junk).length
  max (2*n.size+3) (max (2*(encodeDesc d).length+3) (n.bits.length+2))

private theorem rewind_step_work (c cf : Cfg 1 (rewindInputTM (n := 1)).Q)
    (h : (rewindInputTM (n := 1)).step c = some cf)
    (hw : (c.work 0).read ≠ Γ.start) : cf.work 0 = c.work 0 := by
  have hp := TM.writeAndMove_readBack (c.work 0) hw (idleDir (c.work 0).read)
  rw [show (c.work 0).move (idleDir (c.work 0).read) = c.work 0 by
    simp [idleDir, hw, Tape.move]] at hp
  simp only [Γw.toΓ] at hp
  by_cases hl : c.state = RewindPhase.moveLeft
  · by_cases hi : c.input.read = Γ.start
    all_goals
      have he := h
      simp [TM.step, rewindInputTM, hl, hi] at he
      have hww := congrArg (fun cfg : Cfg 1 (rewindInputTM (n := 1)).Q => cfg.work 0) (Option.some.inj he)
      simpa [hp] using hww.symm
  · cases hq : c.state
    · exact (hl hq).elim
    · have he := h
      simp [TM.step, rewindInputTM, hq] at he
      have hww := congrArg (fun cfg : Cfg 1 (rewindInputTM (n := 1)).Q => cfg.work 0) (Option.some.inj he)
      simpa [hp] using hww.symm
    · simp [TM.step, rewindInputTM, hq] at h

private theorem rewind_reaches_work {s c : Cfg 1 (rewindInputTM (n := 1)).Q} {t : Nat}
    (h : (rewindInputTM (n := 1)).reachesIn t s c) :
    (s.work 0).read ≠ Γ.start → c.work 0 = s.work 0 := by
  induction h with
  | zero => exact fun _ => rfl
  | step hstep _ ih =>
    intro hw
    have hp := rewind_step_work _ _ hstep hw
    exact (ih (by rw [hp]; exact hw)).trans hp

private theorem workSafety_of_short {tm : TM 1} {pre post : Complexity.TapePred 1}
    {b B : Nat} (htm : tm.HoareTime pre post b)
    (hb : ∀ inp work out, pre inp work out → (work 0).head + b ≤ B) :
    tm.HoareSafety pre (fun _ work _ => (work 0).head ≤ B) := by
  intro inp work out hpre c hr
  obtain ⟨s, hs⟩ := tm.reaches_to_reachesIn hr
  obtain ⟨cf,t,ht,hf,hh,_⟩ := htm inp work out hpre
  have hst := tm.reachesIn_le_halt hs hf hh
  have hwork := tm.work_head_reachesIn_bound hs 0
  have hB := hb inp work out hpre
  change (c.work 0).head ≤ (work 0).head + s at hwork
  omega

/-- Real physical work-head cap on all microsteps of this actual one-work
machine. For fixed native descriptor the bound is O_d(log(n+2)); it is
not a uniform logarithmic claim for arbitrary growing descriptors. -/
theorem nativePacketPrep_workSafety (d : TMDesc) (junk : List Bool) :
    let x := encodeDesc d ++ junk
    nativePacketPrepTM.HoareSafety (freshP x)
      (fun _ work _ => (work 0).head ≤ nativePacketWorkBound d junk) := by
  let x := encodeDesc d ++ junk
  let B := nativePacketWorkBound d junk
  let safe : Complexity.TapePred 1 := fun _ work _ => (work 0).head ≤ B
  have hcount : (binaryLengthTM (0 : Fin 1)).HoareSafety (freshP x) safe := by
    intro inp work out h c hr
    have hc := ((binaryLengthTM_hoareTimeSpace (0 : Fin 1) x).2 _ _ _ h c hr).1 0
    exact hc.trans (le_max_left ..)
  have hrew : (rewindInputTM (n := 1)).HoareSafety (countP x) safe := by
    intro inp work out h c hr
    obtain ⟨s, hs⟩ := (rewindInputTM (n := 1)).reaches_to_reachesIn hr
    have he := rewind_reaches_work hs (nat_parked h.2.2.1)
    change c.work 0 = work 0 at he
    have hk : (c.work 0).head = 1 := he ▸ h.2.2.1.2.1
    change (c.work 0).head ≤ B
    rw [hk]
    exact (by omega : 1 ≤ 2*x.length.size+3).trans (le_max_left ..)
  have hpref := workSafety_of_short (B := B) (prefixH d junk) (by
    intro inp work out h
    rw [h.2.1.2.1]
    have hB : 2*(encodeDesc d).length+3 ≤ B :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega)
  have htail := workSafety_of_short (B := B) (tailH d junk) (by
    intro inp work out h
    rw [h.2.1.2.1]
    have hB : x.length.bits.length+2 ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    change 1 + (x.length.bits.length+1) ≤ B
    omega)
  exact seqTM_hoareSafety _ _ (countH x) (countId x)
    (seqTM_hoareTime _ _ (rewindH x) (rewindId x)
      (seqTM_hoareTime _ _ (prefixH d junk) (prefixId d junk) (tailH d junk)))
    hcount
    (seqTM_hoareSafety _ _ (rewindH x) (rewindId x)
      (seqTM_hoareTime _ _ (prefixH d junk) (prefixId d junk) (tailH d junk))
      hrew
      (seqTM_hoareSafety _ _ (prefixH d junk) (prefixId d junk) (tailH d junk) hpref htail))

private theorem tailH_frame (d : TMDesc) (junk : List Bool) :
    let x := encodeDesc d ++ junk
    appendWorkTailTM.HoareTime (prefixP d junk)
      (fun inp work out => inp.HasBinarySuffix junk ∧
        (work 0).cells 0 = Γ.start ∧
        (work 0).HasBinaryContent x.length.bits ∧
        (work 0).head = x.length.bits.length+1 ∧
        out.HasBinaryPrefix (pair (encodeDesc d) x.length.bits))
      (x.length.bits.length+1) := by
  dsimp only
  intro inp work out h
  let x := encodeDesc d ++ junk
  obtain ⟨hi,hw,ho⟩ := h
  let s : Cfg 1 appendWorkTailTM.Q := ⟨false,inp,work,out⟩
  obtain ⟨c,hr,hh,hic,hwc,hwh,hp⟩ := appendWorkTail_reaches_head _ _ s rfl
    (hi.2.2.2 inp.head hi.1) hw.2.hasBinarySuffix ho
  refine ⟨c,_,le_rfl,hr,hh,?_,?_,?_,?_,hp⟩
  · change c.input = inp at hic
    rwa [hic]
  · change (c.work 0).cells = (work 0).cells at hwc
    rw [hwc]
    exact hw.1
  · change (c.work 0).cells = (work 0).cells at hwc
    exact ⟨fun j hj => by rw [hwc]; exact hw.2.2.1 j hj,
      fun j hj => by rw [hwc]; exact hw.2.2.2 j hj⟩
  · change (c.work 0).head = (work 0).head + x.length.bits.length at hwh
    rw [hw.2.1] at hwh
    exact hwh.trans (Nat.add_comm _ _)

/-- Strong endpoint: exact short packet output, untouched input suffix,
and the physical counter head on its first trailing blank. -/
theorem nativePacketPrep_hoareFrame (d : TMDesc) (junk : List Bool) :
    let x := encodeDesc d ++ junk
    nativePacketPrepTM.HoareTime (freshP x)
      (fun inp work out => inp.HasBinarySuffix junk ∧
        (work 0).cells 0 = Γ.start ∧
        (work 0).HasBinaryContent x.length.bits ∧
        (work 0).head = x.length.bits.length+1 ∧
        out.HasBinaryPrefix (pair (encodeDesc d) x.length.bits))
      (binaryLengthTime x.length + 1 + (x.length+3 + 1 +
        (2*(encodeDesc d).length+2 + 1 + (x.length.bits.length+1)))) :=
  seqTM_hoareTime _ _ (countH _) (countId _)
    (seqTM_hoareTime _ _ (rewindH _) (rewindId _)
      (seqTM_hoareTime _ _ (prefixH d junk) (prefixId d junk) (tailH_frame d junk)))

#print axioms nativePacketPrep_hoareFrame
#print axioms nativePacketPrep_workSafety
#print axioms nativePacketPrep_hoare
end PNPBlueprint.FixedAlternation
