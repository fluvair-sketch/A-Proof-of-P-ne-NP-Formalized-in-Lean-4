import PNPBlueprint.SingleClockPairedFuel
import PNPBlueprint.SingleClockProbeLayout

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

/-- Put the fuel producer's work window at 5..8. Its output is redirected
to parked scratch 9; actual output stays entirely untouched. Its work 1
lands DIRECTLY on physical probe clock 6, so no unary clock is copied. -/
def placedPairedFuelTM : TM 10 :=
  placeWorkTM 5 0 pairedLiteralFuelTM.retargetOutput

theorem placedPairedFuel_run (d : TMDesc) :
    let x := encodeDesc d
    let p := prepCheckpoint (d := d) []
    ∃ (f : Cfg 10 placedPairedFuelTM.Q) (t : Nat),
      t ≤ 3*(pair x x).length+23+2*literalFuel d ∧
      placedPairedFuelTM.reachesIn t (placedPairedFuelTM.initCfg (pair x x)) f ∧
      placedPairedFuelTM.halted f ∧ f.input = startedBitsTape (pair x x) ∧
      (∀ i : Fin 10, i.val < 5 → f.work i = startedBitsTape []) ∧
      f.work 5 = p.work 0 ∧ f.work 6 = regTape (literalFuel d) ∧
      f.work 7 = p.input ∧
      (f.work 8).cells = (Tape.init (x.map Γ.ofBool)).cells ∧
      (f.work 8).head = x.length+1 ∧ f.work 9 = p.output ∧ f.output = startedBitsTape [] := by
  dsimp only
  let x := encodeDesc d
  let S := pairedLiteralFuelTM
  obtain ⟨c,t,ht,hr,hh,hi,hfu,h2,h3,hh3,hwork,hout,hvin⟩ := pairedLiteralFuel_run_full d
  have hne : t ≠ 0 := by
    intro h0
    subst t
    cases hr
    have e := congrArg Tape.head hi
    change (0 : Nat) = 1 at e
    omega
  have hR := retargetOutput_positive_run_exact S (pair x x) (Nat.pos_of_ne_zero hne) hr
  obtain ⟨f,hf,hst,hIn,hO,he⟩ :=
    placeWorkTM_reachesIn_init S.retargetOutput 5 0 (pair x x) hR
  have hE := he.resolve_left hne
  subst f
  let f := placeWorkParkedCfg S.retargetOutput 5 0 (S.retargetCfg c)
  have hmid (i : Fin 5) : f.work (placeWorkIdx 5 0 i) = (S.retargetCfg c).work i :=
    placeWorkCfg_work_middle _ _ _ _ _ i
  have hfr (i : Fin 10) (h : i.val < 5) : f.work i = startedBitsTape [] := by
    exact placeWorkCfg_work_extra S.retargetOutput 5 0
      (fun _ : Fin 10 => startedBitsTape []) (S.retargetCfg c) i (by
        unfold placeWorkInMiddle
        omega)
  have hf5 : f.work 5 = c.work 0 := by
    exact (hmid (0 : Fin 5)).trans (retargetCfg_work_lt S c 0 (by decide))
  have hf6 : f.work 6 = c.work 1 := by
    exact (hmid (1 : Fin 5)).trans (retargetCfg_work_lt S c 1 (by decide))
  have hf7 : f.work 7 = c.work 2 := by
    exact (hmid (2 : Fin 5)).trans (retargetCfg_work_lt S c 2 (by decide))
  have hf8 : f.work 8 = c.work 3 := by
    exact (hmid (3 : Fin 5)).trans (retargetCfg_work_lt S c 3 (by decide))
  have hf9 : f.work 9 = c.output := by
    exact (hmid (4 : Fin 5)).trans (retargetCfg_work_last S c)
  exact ⟨f,t,ht,hf,hh,hi,hfr,hf5.trans hwork,hf6.trans hfu,
    hf7.trans hvin,(congrArg Tape.cells hf8).trans h3,
    (congrArg Tape.head hf8).trans hh3,hf9.trans hout,rfl⟩

#print axioms placedPairedFuel_run
end PNPBlueprint.FixedAlternation.NativeSafety
