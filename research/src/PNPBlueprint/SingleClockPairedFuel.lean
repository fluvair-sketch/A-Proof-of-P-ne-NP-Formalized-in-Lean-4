import PNPBlueprint.SingleClockParkedFuel
import PNPBlueprint.SingleClockSplitRewind

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def pairedLiteralFuelTM : TM 4 :=
  seqTM splitRewindLiteralTM (retargetLiteralFuelTM.liftTM 1)

/-- End-to-end physical producer from the genuine repeated pair.
The read-only pair is restored and remains parked at cell 1; work cell
1 carries the exact rolled clock; work 2 carries the first d; work 3
preserves the actual alternate copy produced by the initial split. -/
theorem pairedLiteralFuel_run_full (d : TMDesc) :
    let x := encodeDesc d
    ∃ (c : Cfg 4 pairedLiteralFuelTM.Q) (t : Nat),
      t ≤ 3*(pair x x).length+23+2*literalFuel d ∧
      pairedLiteralFuelTM.reachesIn t (pairedLiteralFuelTM.initCfg (pair x x)) c ∧
      pairedLiteralFuelTM.halted c ∧
      c.input = startedBitsTape (pair x x) ∧ c.work 1 = regTape (literalFuel d) ∧
      (c.work 2).cells = (Tape.init (x.map Γ.ofBool)).cells ∧
      (c.work 3).cells = (Tape.init (x.map Γ.ofBool)).cells ∧
      (c.work 3).head = x.length+1 ∧
      c.work 0 = (prepCheckpoint (d:=d) []).work 0 ∧
      c.output = (prepCheckpoint (d:=d) []).output ∧
      c.work 2 = (prepCheckpoint (d:=d) []).input := by
  dsimp only
  let x := encodeDesc d
  let F := retargetLiteralFuelTM.liftTM 1
  let I := startedBitsTape (pair x x)
  obtain ⟨c,s,hs,hr,hh,hi,h0,h1,h2,h3,h3h,ho⟩ := splitRewindLiteral_run x
  have hI : I.read ≠ Γ.start := Tape.init_ofBool_move_right_read_ne_start _
  have hW : ∀ i, (c.work i).read ≠ Γ.start := by
    intro i; fin_cases i
    · change (c.work 0).read ≠ Γ.start
      rw [h0]; exact Tape.init_ofBool_move_right_read_ne_start []
    · change (c.work 1).read ≠ Γ.start
      rw [h1]; exact Tape.init_ofBool_move_right_read_ne_start []
    · change (c.work 2).read ≠ Γ.start
      rw [h2]; exact Tape.init_ofBool_move_right_read_ne_start x
    · change (c.work 3).read ≠ Γ.start
      rw [Tape.read,h3,h3h]
      exact (Tape.StartInvariant.init_ofBool x).2 _ (by omega)
  have hO : c.output.read ≠ Γ.start := by
    rw [ho]; exact Tape.init_ofBool_move_right_read_ne_start []
  have hip : transitionInput c.input = c.input := transitionInput_eq_self (hi.symm ▸ hI)
  have hwp : (fun i => transitionTape (c.work i)) = c.work :=
    funext fun i => transitionTape_eq_self (hW i)
  have hop : transitionTape c.output = c.output := transitionTape_eq_self hO
  have hfr (j : Fin 1) : 1 ≤ (c.work 3).head ∧ (c.work 3).read ≠ Γ.start :=
    ⟨by omega,hW 3⟩
  have spec := liftTM_hoareTime_frame retargetLiteralFuelTM (fun _ : Fin 1 => c.work 3)
    hfr (retargetLiteralFuel_keeps_real d I hI)
  have hc : (c.input = I ∧
      retargetLiteralFuelPre d c.input (fun i : Fin 3 => c.work (Fin.castAdd 1 i)) c.output) ∧
      ∀ j : Fin 1, c.work (Fin.natAdd 3 j) = c.work 3 := by
    refine ⟨⟨hi,h2,h0,h1,ho⟩, ?_⟩
    intro j
    rw [Subsingleton.elim j 0]
    rfl
  obtain ⟨q,t,ht,hq,hqh,⟨hqi,hret⟩,hspare⟩ := spec c.input c.work c.output hc
  have hrq : F.reachesIn t
      ⟨F.qstart,transitionInput c.input,fun i => transitionTape (c.work i),transitionTape c.output⟩ q := by
    simpa only [hip,hwp,hop] using hq
  have htot := seqTM_reachesIn_of_reachesIn splitRewindLiteralTM F hr hh hrq
  obtain ⟨hvin,hcounter,hfuel,hpacket⟩ := hret
  have hthird : q.work 3 = c.work 3 := hspare 0
  have ht' : t ≤ 2*literalFuel d+4 := ht
  have htime : s+1+t ≤ 3*(pair x x).length+23+2*literalFuel d := by omega
  refine ⟨phase2Wrap splitRewindLiteralTM F q,s+1+t,htime,htot,
    congrArg Sum.inr hqh,hqi,hfuel,?_,congrArg Tape.cells hthird |>.trans h3,
    congrArg Tape.head hthird |>.trans h3h,hcounter,hpacket,hvin⟩
  change (q.work 2).cells = _
  change q.work 2 = (prepCheckpoint (d := d) []).input at hvin
  rw [hvin]
  simp [prepCheckpoint,x]

theorem pairedLiteralFuel_run (d : TMDesc) :
    let x := encodeDesc d
    ∃ (c : Cfg 4 pairedLiteralFuelTM.Q) (t : Nat),
      t ≤ 3*(pair x x).length+23+2*literalFuel d ∧
      pairedLiteralFuelTM.reachesIn t (pairedLiteralFuelTM.initCfg (pair x x)) c ∧
      pairedLiteralFuelTM.halted c ∧
      c.input = startedBitsTape (pair x x) ∧ c.work 1 = regTape (literalFuel d) ∧
      (c.work 2).cells = (Tape.init (x.map Γ.ofBool)).cells ∧
      (c.work 3).cells = (Tape.init (x.map Γ.ofBool)).cells ∧
      (c.work 3).head = x.length+1 := by
  dsimp only
  obtain ⟨c,t,ht,hr,hh,hi,hf,h2,h3,hh3,_,_,_⟩ := pairedLiteralFuel_run_full d
  exact ⟨c,t,ht,hr,hh,hi,hf,h2,h3,hh3⟩

#print axioms pairedLiteralFuel_run_full
#print axioms pairedLiteralFuel_run
end PNPBlueprint.FixedAlternation.NativeSafety
