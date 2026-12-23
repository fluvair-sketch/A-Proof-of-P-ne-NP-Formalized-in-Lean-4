/-
Some init/seek seam proofs in this module adapt Complexitylib's
Models/TuringMachine/UTM/ClockedUtm.lean (Samuel Schlesinger, 2025),
released under Apache 2.0, pinned revision 1d31cd7627ebca5290ae808c15ed74a49d227baa.
-/
import PNPBlueprint.SingleClockMeteredRawDriver
import Complexitylib.Models.TuringMachine.UTM.HierarchySupport
import Complexitylib.Models.TuringMachine.UTM.ClockedUtm

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

/-- Entry data for the actual seven-work-tape interpreter loop. The
description and simulated input are finite stock bit encodings. The
clock is its physical unary tape at the right frontier, not a numeric
annotation. -/
def nativeProbeLoopPre (α x : List Bool) (fuel : Nat) : TM.TapePred 7 :=
  fun input work out =>
    SimInv α ((decodeDesc α).toTM.initCfg x) input
      (fun i : Fin 6 => work (Fin.castAdd 1 i)) out ∧
    (work clkT).cells = regCells fuel ∧
    (work clkT).head = max fuel 1 ∧
    out.cells 0 = Γ.start ∧ (∀ j, 1 ≤ j → out.cells j ≠ Γ.start) ∧
    out.head = 1

def nativeProbeLoopPost (α : List Bool) (c : Cfg 1 (decodeDesc α).toTM.Q) : TM.TapePred 7 :=
  fun input work out =>
    SimInv α c input (fun i : Fin 6 => work (Fin.castAdd 1 i)) out ∧
    (work clkT).cells = regCells 0 ∧ (work clkT).head = 1 ∧
    out.cells 1 = Γ.one

/-- The stock finite binary table scanner and its seven-tape loop
physically realize every successful positive exact probe. Both cases
(halt exactly at the budget, still running) retain the full configuration
in the shifted physical tapes, rather than returning a timeout verdict. -/
theorem clockedLoop_exact_probe_native (α x : List Bool)
    (hterm : TerminatedRegion α) (fuel : Nat) (hfuel : 1 ≤ fuel)
    (c : Cfg 1 (decodeDesc α).toTM.Q)
    (hprobe : probeExact (decodeDesc α).toTM fuel ((decodeDesc α).toTM.initCfg x) = some c) :
    clockedLoop.HoareTime (nativeProbeLoopPre α x fuel) (nativeProbeLoopPost α c)
      ((fuel+1)*(240*(α.length+1)^2+10)) := by
  have hr := (probeExact_iff _ _ _ _).mp hprobe
  have hpoly : (fuel+1)*(utmStepTime α+10) ≤ (fuel+1)*(240*(α.length+1)^2+10) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (utmStepTime_le_sq α) _)
  rintro inp work out ⟨hsi,hclk,hhead,h0,hns,hoh⟩
  rcases clocked_loop_simulates α x hterm fuel inp work out hsi hclk hhead h0 hns hoh with ⟨yes,no⟩
  by_cases hh : (decodeDesc α).toTM.halted c
  · obtain ⟨outCfg,t,ht,hreach,hstop,hInv,hcells,hhead',_,_,_,hverdict⟩ :=
      yes fuel c (Nat.le_refl _) hr hh
    have maxFuel : max fuel 1 = fuel := max_eq_left hfuel
    rw [maxFuel,Nat.sub_self] at hcells hhead'
    refine ⟨outCfg,t,ht.trans hpoly,hreach,hstop,hInv,hcells,?_,hverdict⟩
    exact hhead'
  · obtain ⟨outCfg,t,ht,hreach,hstop,hInv,hcells,hhead',_,_,_,hverdict⟩ :=
      no c hfuel hr hh
    exact ⟨outCfg,t,ht.trans hpoly,hreach,hstop,hInv,hcells,hhead',hverdict⟩

#print axioms clockedLoop_exact_probe_native

/-- A single fixed exponent for actual running time once the external
fuel is polynomial in total bit length. Numeric source-machine clocks
never occur in this bound. -/
theorem clockedLoop_exact_probe_poly (α x : List Bool)
    (hterm : TerminatedRegion α) (fuel B r : Nat) (hfuel : 1 ≤ fuel)
    (hα : α.length ≤ B) (hbudget : fuel+1 ≤ (B+1)^r)
    (c : Cfg 1 (decodeDesc α).toTM.Q)
    (hprobe : probeExact (decodeDesc α).toTM fuel ((decodeDesc α).toTM.initCfg x) = some c) :
    clockedLoop.HoareTime (nativeProbeLoopPre α x fuel) (nativeProbeLoopPost α c)
      (250*(B+1)^(r+2)) := by
  refine (clockedLoop_exact_probe_native α x hterm fuel hfuel c hprobe).mono_bound ?_
  have hadd := Nat.add_le_add_right hα 1
  have hpow := Nat.pow_le_pow_left hadd 2
  have hpos : 1 ≤ (B+1)^2 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  calc
    (fuel+1)*(240*(α.length+1)^2+10)
        ≤ (B+1)^r*(240*(B+1)^2+10) :=
      Nat.mul_le_mul hbudget (Nat.add_le_add_right (Nat.mul_le_mul_left 240 hpow) 10)
    _ ≤ (B+1)^r*(250*(B+1)^2) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 250*(B+1)^(r+2) := by rw [pow_add]; ac_rfl

#print axioms clockedLoop_exact_probe_poly


private theorem natAdd_eq_clkT' (j : Fin 1) : Fin.natAdd 6 j = clkT := by
  obtain ⟨jv, hj⟩ := j
  obtain rfl : jv = 0 := by omega
  rfl

/-- The six embedded body tapes are not the clock tape. -/
private theorem castAdd_ne_clkT' (k : Fin 6) : Fin.castAdd 1 k ≠ clkT := by
  intro h
  have hv : k.val = 6 := congrArg Fin.val h
  have := k.isLt
  omega

/-- A non-clock index of the 7-tape layout is one of the six body tapes. -/
private theorem val_lt_of_ne_clkT' {k : Fin 7} (h : k ≠ clkT) : k.val < 6 := by
  have h7 := k.isLt
  have hc : (clkT : Fin 7).val = 6 := rfl
  rcases Nat.lt_or_ge k.val 6 with h6 | h6
  · exact h6
  · exact absurd (Fin.ext (by omega : k.val = clkT.val)) h

-- ════════════════════════════════════════════════════════════════════════
-- regCells parking (local copies)
-- ════════════════════════════════════════════════════════════════════════

/-- A frontier-parked clock tape reads a non-`▷` symbol. -/
private theorem clk_read_ne_start' {t : Tape} {v : ℕ}
    (hc : t.cells = regCells v) (hh : t.head = max v 1) :
    t.read ≠ Γ.start := by
  rw [Tape.read, hh, hc]
  exact regCells_ne_start (le_max_right v 1)
private def body6Shape (α x : List Bool) (w : Fin 6 → Tape) : Prop :=
  (w 0).cells = (fun k => if k = 0 then Γ.start else if k = 1 then Γ.blank
    else (((x.map Γ.ofBool))[k - 2]?).getD Γ.blank) ∧ (w 0).head = 1 ∧
  (w 1).HoldsExact [] ∧ (w 1).head = 1 ∧
  (w 2).HoldsExact [] ∧ (w 2).head = 1 ∧
  (w 3).HoldsExact (takeField (groupPairs α)).1 ∧ (w 3).head = 1 ∧
  (w 4).HoldsExact (groupPairs α) ∧ (w 4).head = 1 ∧
  (w 5).HoldsExact [] ∧ (w 5).head = 1

/-- Exit of the (lifted) init phase: six shaped UTM tapes, blank parked
    output, and the untouched register-parked clock. -/
private def initPost7 (α x : List Bool) (V : ℕ) : TM.TapePred 7 :=
  fun inp work out =>
    inp.cells = (Tape.init ((pair α x).map Γ.ofBool)).cells ∧
    body6Shape α x (fun k : Fin 6 => work (Fin.castAdd 1 k)) ∧
    out.cells = (Tape.init []).cells ∧ out.head = 1 ∧
    work clkT = regTape V

/-- Entry of the frontier-seek phase (`initPost7` after the seam, with the
    input head bounced off `▷`). -/
private def seekPre (α x : List Bool) (V : ℕ) : TM.TapePred 7 :=
  fun inp work out =>
    inp.cells = (Tape.init ((pair α x).map Γ.ofBool)).cells ∧ 1 ≤ inp.head ∧
    body6Shape α x (fun k : Fin 6 => work (Fin.castAdd 1 k)) ∧
    work clkT = regTape V ∧
    out.cells = (Tape.init []).cells ∧ out.head = 1

/-- Exit of the frontier-seek phase: the clock head has walked to the
    frontier `max V 1`. -/
private def seekPost (α x : List Bool) (V : ℕ) : TM.TapePred 7 :=
  fun inp work out =>
    inp.cells = (Tape.init ((pair α x).map Γ.ofBool)).cells ∧ 1 ≤ inp.head ∧
    body6Shape α x (fun k : Fin 6 => work (Fin.castAdd 1 k)) ∧
    (work clkT).cells = regCells V ∧ (work clkT).head = max V 1 ∧
    out.cells = (Tape.init []).cells ∧ out.head = 1

/-- Every shaped UTM work tape is parked: it reads a non-`▷` symbol. -/
private theorem body6Shape_reads {α x : List Bool} {w : Fin 6 → Tape}
    (h : body6Shape α x w) : ∀ k : Fin 6, (w k).read ≠ Γ.start := by
  obtain ⟨hw0c, hw0h, hw1, hw1h, hw2, hw2h, hw3, hw3h, hw4, hw4h, hw5, hw5h⟩ := h
  intro k
  rcases k with ⟨kv, hv⟩
  rcases kv with _ | _ | _ | _ | _ | _ | n
  · show (w 0).read ≠ Γ.start
    rw [Tape.read, hw0h, hw0c]
    simp
  · exact SimInv.read_ne_start_of_holdsExact hw1 hw1h.ge
  · exact SimInv.read_ne_start_of_holdsExact hw2 hw2h.ge
  · exact SimInv.read_ne_start_of_holdsExact hw3 hw3h.ge
  · exact SimInv.read_ne_start_of_holdsExact hw4 hw4h.ge
  · exact SimInv.read_ne_start_of_holdsExact hw5 hw5h.ge
  · exact absurd hv (by omega)

/-- The canonical register tape is parked at cell 1. -/
private theorem regT_read_ne_start (V : ℕ) : (regTape V).read ≠ Γ.start := by
  show regCells V 1 ≠ Γ.start
  exact regCells_ne_start le_rfl

private theorem initPhase (α x : List Bool) (V : ℕ) :
    (initTM.liftTM 1).HoareTime (clockedUtmPre α x V) (initPost7 α x V)
      (4 * (pair α x).length + 4 * (groupPairs α).length + 24) := by
  have hex : ∀ j : Fin 1, 1 ≤ (regTape V).head ∧ (regTape V).read ≠ Γ.start :=
    fun _ => ⟨le_rfl, regT_read_ne_start V⟩
  refine (liftTM_hoareTime_frame initTM (fun _ : Fin 1 => regTape V) hex
    (initTM_hoareTime_started α x)).consequence ?_ ?_ le_rfl
  · rintro inp work out ⟨hic, hih, hw, hclk, hoc, hoh⟩
    exact ⟨⟨hic, hih, hw, hoc, hoh⟩,
      fun j => by rw [natAdd_eq_clkT' j]; exact hclk⟩
  · rintro inp work out ⟨⟨hic, hw0c, hw0h, hw1, hw1h, hw2, hw2h, hw3, hw3h,
      hw4, hw4h, hw5, hw5h, hoc, hoh⟩, hpin⟩
    refine ⟨hic, ⟨hw0c, hw0h, hw1, hw1h, hw2, hw2h, hw3, hw3h, hw4, hw4h,
      hw5, hw5h⟩, hoc, hoh, ?_⟩
    rw [← natAdd_eq_clkT' ⟨0, Nat.zero_lt_one⟩]
    exact hpin _

/-- Seam init → seek: the combinator transition bounces the input head off
    `▷` and is the identity on every parked tape. -/
private theorem initSeam (α x : List Bool) (V : ℕ) :
    ∀ inp work out, initPost7 α x V inp work out →
      seekPre α x V (transitionInput inp)
        (fun i => transitionTape (work i)) (transitionTape out) := by
  rintro inp work out ⟨hic, hshape, hoc, hoh, hclk⟩
  have hinp0 : inp.cells 0 = Γ.start := by
    rw [hic]
    simp [Tape.init]
  have hout_read : out.read ≠ Γ.start := by
    rw [Tape.read, hoh, hoc]
    simp [Tape.init]
  have hwtr : (fun i : Fin 7 => transitionTape (work i)) = work := by
    funext i
    refine transitionTape_eq_self ?_
    by_cases hi : i = clkT
    · subst hi
      rw [hclk]
      exact regT_read_ne_start V
    · exact body6Shape_reads hshape ⟨i.val, val_lt_of_ne_clkT' hi⟩
  have hotr : transitionTape out = out := transitionTape_eq_self hout_read
  rw [hwtr, hotr]
  exact ⟨by rw [transitionInput_cells]; exact hic,
    transitionInput_head_ge inp hinp0, hshape, hclk, hoc, hoh⟩

-- ════════════════════════════════════════════════════════════════════════
-- Phase 2: the frontier seek
-- ════════════════════════════════════════════════════════════════════════

/-- The frontier-seek phase: `seekFrontierTM_hoareTime` instantiated
    pointwise, everything but the clock head exactly preserved. -/
private theorem seekPhase (α x : List Bool) (V : ℕ) :
    seekFrontierTM.HoareTime (seekPre α x V) (seekPost α x V) (V + 3) := by
  rintro inp work out ⟨hic, hih, hshape, hclk, hoc, hoh⟩
  have hinp : inp.read ≠ Γ.start := by
    rw [Tape.read, hic]
    exact (Tape.StartInvariant.init_ofBool (pair α x)).2 inp.head hih
  have hothers : ∀ i : Fin 7, i ≠ clkT → (work i).read ≠ Γ.start := fun i hi =>
    body6Shape_reads hshape ⟨i.val, val_lt_of_ne_clkT' hi⟩
  have hout : out.read ≠ Γ.start := by
    rw [Tape.read, hoh, hoc]
    simp [Tape.init]
  obtain ⟨c', t, ht, hr, hh, hin', hwoth, hckc, hckh, hout'⟩ :=
    seekFrontierTM_hoareTime V inp work out hclk hinp hothers hout
      inp work out ⟨rfl, rfl, rfl⟩
  refine ⟨c', t, ht, hr, hh, ?_, ?_, ?_, hckc, hckh, ?_, ?_⟩
  · rw [hin']
    exact hic
  · rw [hin']
    exact hih
  · have hproj : (fun k : Fin 6 => c'.work (Fin.castAdd 1 k))
        = fun k : Fin 6 => work (Fin.castAdd 1 k) :=
      funext fun k => hwoth _ (castAdd_ne_clkT' k)
    rw [hproj]
    exact hshape
  · rw [hout']
    exact hoc
  · rw [hout']
    exact hoh

/-- Seam seek → loop: the transition is the identity on the parked tapes,
    and the init shape realizes `SimInv` at the interpreted machine's
    initial configuration (`initPost_simInv`). -/
private theorem seekSeam (α x : List Bool) (V : ℕ) :
    ∀ inp work out, seekPost α x V inp work out →
      nativeProbeLoopPre α x V (transitionInput inp)
        (fun i => transitionTape (work i)) (transitionTape out) := by
  rintro inp work out ⟨hic, hih, hshape, hckc, hckh, hoc, hoh⟩
  have hinp0 : inp.cells 0 = Γ.start := by
    rw [hic]
    simp [Tape.init]
  have hout_read : out.read ≠ Γ.start := by
    rw [Tape.read, hoh, hoc]
    simp [Tape.init]
  have hwtr : (fun i : Fin 7 => transitionTape (work i)) = work := by
    funext i
    refine transitionTape_eq_self ?_
    by_cases hi : i = clkT
    · subst hi
      exact clk_read_ne_start' hckc hckh
    · exact body6Shape_reads hshape ⟨i.val, val_lt_of_ne_clkT' hi⟩
  have hotr : transitionTape out = out := transitionTape_eq_self hout_read
  rw [hwtr, hotr]
  obtain ⟨hw0c, hw0h, hw1, hw1h, hw2, hw2h, hw3, hw3h, hw4, hw4h, hw5, hw5h⟩ :=
    hshape
  refine ⟨?_, hckc, hckh, ?_, ?_, hoh⟩
  · exact initPost_simInv α x (transitionInput inp)
      (fun k : Fin 6 => work (Fin.castAdd 1 k)) out
      ⟨by rw [transitionInput_cells]; exact hic, hw0c, hw0h, hw1, hw1h,
       hw2, hw2h, hw3, hw3h, hw4, hw4h, hw5, hw5h, hoc, hoh⟩
      (transitionInput_head_ge inp hinp0)
  · rw [hoc]
    simp [Tape.init]
  · intro j hj
    rw [hoc]
    simp [Tape.init, show j ≠ 0 by omega]

/-- Parse finite inputs, seek the physical unary frontier, and preserve the
prefix configuration by stopping before the standard UTM's output extractor. -/
def nativePhysicalProbeTM : TM 7 :=
  seqTM (initTM.liftTM 1) (seqTM seekFrontierTM clockedLoop)

def nativePhysicalProbeTime (α x : List Bool) (V : Nat) : Nat :=
  4*(pair α x).length + 4*(groupPairs α).length + 24 + 1 + (V+3) + 1 +
    (V+1)*(240*(α.length+1)^2+10)

theorem nativePhysicalProbe_from_bits (α x : List Bool) (hterm : TerminatedRegion α)
    (V : Nat) (hV : 1 ≤ V) (c : Cfg 1 (decodeDesc α).toTM.Q)
    (hprobe : probeExact (decodeDesc α).toTM V ((decodeDesc α).toTM.initCfg x) = some c) :
    nativePhysicalProbeTM.HoareTime (clockedUtmPre α x V) (nativeProbeLoopPost α c)
      (nativePhysicalProbeTime α x V) := by
  refine HoareTime.mono_bound
    (seqTM_hoareTime (initTM.liftTM 1) _
      (initPhase α x V) (initSeam α x V)
      (seqTM_hoareTime seekFrontierTM _ (seekPhase α x V) (seekSeam α x V)
        (clockedLoop_exact_probe_native α x hterm V hV c hprobe))) ?_
  unfold nativePhysicalProbeTime
  generalize (V+1)*(240*(α.length+1)^2+10) = L
  omega

#print axioms nativePhysicalProbe_from_bits


/-- An early halt is physically marked by a nonzero remaining unary
clock (cell 1 is one), not confused with successful exact-fuel exit.
The stock do-while loop spends one step on a halting initial state;
the condition V≥2 makes even that case unambiguous. -/
theorem clockedLoop_early_halt_native (α x : List Bool)
    (hterm : TerminatedRegion α) (fuel : Nat) (hfuel : 2 ≤ fuel)
    (hprobe : probeExact (decodeDesc α).toTM fuel ((decodeDesc α).toTM.initCfg x) = none) :
    clockedLoop.HoareTime (nativeProbeLoopPre α x fuel)
      (fun _ work _ => (work clkT).cells 1 = Γ.one)
      ((fuel+1)*(240*(α.length+1)^2+10)) := by
  have hpoly : (fuel+1)*(utmStepTime α+10) ≤ (fuel+1)*(240*(α.length+1)^2+10) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (utmStepTime_le_sq α) _)
  rcases (decodeDesc α).toTM.halt_or_run_dichotomy ((decodeDesc α).toTM.initCfg x) fuel with
    ⟨T,c,hT,hr,hh⟩ | ⟨c,hr,_⟩
  · have hlt : T < fuel := by
      by_contra h
      have he : T = fuel := by omega
      subst fuel
      rw [(probeExact_iff _ _ _ _).mpr hr] at hprobe
      contradiction
    rintro inp work out ⟨hsi,hclk,hhead,h0,hns,hoh⟩
    obtain ⟨cf,t,ht,hreach,hstop,_,hc,_,_,_,_,_⟩ :=
      (clocked_loop_simulates α x hterm fuel inp work out hsi hclk hhead h0 hns hoh).1
        T c hT hr hh
    have hb : (T+1)*(utmStepTime α+10) ≤ (fuel+1)*(utmStepTime α+10) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hT _)
    have hone : 1 ≤ fuel-max T 1 := by omega
    exact ⟨cf,t,ht.trans (hb.trans hpoly),hreach,hstop,by
      change (cf.work clkT).cells 1 = Γ.one
      rw [hc]; exact regCells_one (by omega) hone⟩
  · rw [(probeExact_iff _ _ _ _).mpr hr] at hprobe
    contradiction

/-- For all finite terminated descriptors and positive budgets ≥2, the
ordinary parsed probe either leaves the exact config plus a blank clock
cell 1, or reports an early halt by a one there. The latter tag is
separate from both the simulated verdict and the stock loop's verdict. -/
theorem nativePhysicalProbe_total_from_bits (α x : List Bool) (hterm : TerminatedRegion α)
    (V : Nat) (hV : 2 ≤ V) :
    nativePhysicalProbeTM.HoareTime (clockedUtmPre α x V)
      (match probeExact (decodeDesc α).toTM V ((decodeDesc α).toTM.initCfg x) with
       | none => fun _ work _ => (work clkT).cells 1 = Γ.one
       | some c => fun inp work out => nativeProbeLoopPost α c inp work out ∧
            (work clkT).cells 1 = Γ.blank)
      (nativePhysicalProbeTime α x V) := by
  cases hprobe : probeExact (decodeDesc α).toTM V ((decodeDesc α).toTM.initCfg x) with
  | some c =>
    apply (nativePhysicalProbe_from_bits α x hterm V (by omega) c hprobe).strengthen_post
    rintro inp work out h
    exact ⟨h,by rw [h.2.1]; exact regCells_blank (by omega)⟩
  | none =>
    refine HoareTime.mono_bound
      (seqTM_hoareTime (initTM.liftTM 1) _
        (initPhase α x V) (initSeam α x V)
        (seqTM_hoareTime seekFrontierTM _ (seekPhase α x V) (seekSeam α x V)
          (clockedLoop_early_halt_native α x hterm V hV hprobe))) ?_
    unfold nativePhysicalProbeTime
    generalize (V+1)*(240*(α.length+1)^2+10) = L
    omega

#print axioms clockedLoop_early_halt_native
#print axioms nativePhysicalProbe_total_from_bits


/-- The exact physical probe applies to the literal compiler-generated
descriptor, running it on the short unpadded description only. Thus the
input actually read here is (pair d d), not the expanded own pad. -/
theorem physicallyProbe_literalCompiler {k : Nat} (D : TM k) :
    let M := nativePackedCompilerTM D
    let d := encodeDesc M.descOfTM
    let V := nativePackedPrepCost d.length d.length d.length.bits.length
    ∃ c : Cfg 1 (decodeDesc d).toTM.Q,
      (decodeDesc d).toTM.reachesIn V ((decodeDesc d).toTM.initCfg d) c ∧
      c.state.val = (rawCompilerCheckpoint D []).state.val ∧
      nativePhysicalProbeTM.HoareTime (clockedUtmPre d d V) (nativeProbeLoopPost d c)
        (nativePhysicalProbeTime d d V) := by
  dsimp only
  let M := nativePackedCompilerTM D
  let d := encodeDesc M.descOfTM
  let V := nativePackedPrepCost d.length d.length d.length.bits.length
  have hd : decodeDesc d = M.descOfTM := decodeDesc_encodeDesc M.descOfTM_wf
  have hregion : TerminatedRegion d :=
    terminatedRegion_encodeDesc_plain M.descOfTM_wf (descOfTM_entries_ne_nil M)
  have hpos : 1 ≤ V := by
    unfold V nativePackedPrepCost
    omega
  have hroot : M.descOfTM.toTM.reachesIn V (M.descOfTM.toTM.initCfg d)
      (rawCompilerCheckpoint D []) := rawCompiler_zero_probe D
  have hex : ∃ c : Cfg 1 (decodeDesc d).toTM.Q,
      (decodeDesc d).toTM.reachesIn V ((decodeDesc d).toTM.initCfg d) c ∧
      c.state.val = (rawCompilerCheckpoint D []).state.val := by
    rw [hd]
    exact ⟨rawCompilerCheckpoint D [],hroot,rfl⟩
  obtain ⟨c,hc,hs⟩ := hex
  exact ⟨c,hc,hs,nativePhysicalProbe_from_bits d d hregion V hpos c
    ((probeExact_iff _ _ _ _).mpr hc)⟩

#print axioms physicallyProbe_literalCompiler

end PNPBlueprint.FixedAlternation.NativeSafety
