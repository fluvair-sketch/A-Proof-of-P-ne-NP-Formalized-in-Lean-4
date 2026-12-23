import PNPBlueprint.SingleClockFuelPlacement
import PNPBlueprint.SingleClockPhysicalProbeFrame

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

def actualLiteralProbeTM : TM 10 :=
  seqTM placedPairedFuelTM clearThenPhysicalProbeTM

def actualLiteralProbeTime (d : TMDesc) : Nat :=
  let x := encodeDesc d
  let b := x.length.bits
  3*(pair x x).length+34+2*literalFuel d+b.length+clearWorkTimeBound b.length+
    nativePhysicalProbeTime x x (literalFuel d)

private theorem binaryParkedFromContents (t : Tape) (b : List Bool)
    (h : t.cells = (Tape.init (b.map Γ.ofBool)).cells)
    (hhead : 1 ≤ t.head) : Parked t ∧ t.cells 0 = Γ.start := by
  exact ⟨⟨hhead,by rw [h]; exact (Tape.StartInvariant.init_ofBool b).2⟩,
    by rw [h]; rfl⟩

/-- Actual paired short descriptor → exact checkpoint, from the genuine
initialized input tape. All phases are fixed TMs; the supplied input
is exactly the finite repeated raw description, without any pad. -/
theorem actualLiteralProbe_run (d : TMDesc)
    (hregion : TerminatedRegion (encodeDesc d))
    (q : Cfg 1 (decodeDesc (encodeDesc d)).toTM.Q)
    (hq : probeExact (decodeDesc (encodeDesc d)).toTM (literalFuel d)
        ((decodeDesc (encodeDesc d)).toTM.initCfg (encodeDesc d)) = some q) :
    ∃ (c : Cfg 10 actualLiteralProbeTM.Q) (t : Nat),
      t ≤ actualLiteralProbeTime d ∧
      actualLiteralProbeTM.reachesIn t
        (actualLiteralProbeTM.initCfg (pair (encodeDesc d) (encodeDesc d))) c ∧
      actualLiteralProbeTM.halted c ∧
      nativeProbeLoopPost (encodeDesc d) q c.input (fun i => c.work (Fin.castAdd 3 i)) c.output := by
  let x := encodeDesc d
  let p := prepCheckpoint (d:=d) []
  obtain ⟨f,s,hs,hr,hh,hi,hwblank,h5,h6,h7,h8,h8h,h9,ho⟩ := placedPairedFuel_run d
  have h5c : (f.work 5).cells = (Tape.init (x.length.bits.map Γ.ofBool)).cells := by
    rw [h5]
    simp [p,prepCheckpoint,x]
  have h5h : (f.work 5).head = x.length.bits.length+1 := by
    rw [h5]
    simp [p,prepCheckpoint,x]
  have h7h : (f.work 7).head = x.length+1 := by rw [h7]; rfl
  have h7c : (f.work 7).cells = (Tape.init (x.map Γ.ofBool)).cells := by
    rw [h7]
    simp [p,prepCheckpoint,x]
  have h9h : (f.work 9).head = (pair x x.length.bits).length+1 := by
    rw [h9]
    simp [p,prepCheckpoint,x]
  have h9c : (f.work 9).cells = (Tape.init ((pair x x.length.bits).map Γ.ofBool)).cells := by
    rw [h9]
    simp [p,prepCheckpoint,x]
  have allW (i : Fin 10) : Parked (f.work i) ∧ (f.work i).cells 0 = Γ.start := by
    by_cases hlt : i.val < 5
    · rw [hwblank i hlt]
      exact binaryParkedFromContents _ [] rfl (by decide)
    · fin_cases i
      all_goals (try (exfalso; apply hlt; decide))
      · change Parked (f.work 5) ∧ _
        exact binaryParkedFromContents _ _ h5c (by omega)
      · change Parked (f.work 6) ∧ (f.work 6).cells 0 = Γ.start
        rw [h6]
        exact ⟨⟨le_rfl,fun j hj => regCells_ne_start hj⟩,rfl⟩
      · change Parked (f.work 7) ∧ _
        exact binaryParkedFromContents _ _ h7c (by omega)
      · change Parked (f.work 8) ∧ _
        exact binaryParkedFromContents _ _ h8 (by omega)
      · change Parked (f.work 9) ∧ _
        exact binaryParkedFromContents _ _ h9c (by omega)
  have hpos : 1 ≤ literalFuel d := by
    simp only [literalFuel,nativePackedPrepCost]
    omega
  have hspec := clearThenPhysicalProbe_hoare x hregion (literalFuel d) hpos q hq x.length.bits
    f.input f.work f.output hi ho (fun i => (allW i).1) (fun i => (allW i).2) hwblank
    h5c h5h.le h6
  obtain ⟨c,t,ht,hc,hch,hpost,_⟩ := hspec f.input f.work f.output ⟨rfl,rfl,rfl⟩
  have hIread : f.input.read ≠ Γ.start := by
    rw [hi]
    exact Tape.init_ofBool_move_right_read_ne_start _
  have hOread : f.output.read ≠ Γ.start := by
    rw [ho]
    exact Tape.init_ofBool_move_right_read_ne_start []
  have hInput : transitionInput f.input = f.input := transitionInput_eq_self hIread
  have hWork : (fun i => transitionTape (f.work i)) = f.work :=
    funext fun i => transitionTape_eq_self (allW i).1.read_ne_start
  have hOutput : transitionTape f.output = f.output := transitionTape_eq_self hOread
  have hc' : clearThenPhysicalProbeTM.reachesIn t
      ⟨clearThenPhysicalProbeTM.qstart,transitionInput f.input,
        fun i => transitionTape (f.work i),transitionTape f.output⟩ c := by
    simpa only [hInput,hWork,hOutput] using hc
  have hf := seqTM_reachesIn_of_reachesIn placedPairedFuelTM clearThenPhysicalProbeTM hr hh hc'
  have hs' : s ≤ 3*(pair x x).length+23+2*literalFuel d := hs
  have ht' : t ≤ x.length.bits.length+10+clearWorkTimeBound x.length.bits.length+
      nativePhysicalProbeTime x x (literalFuel d) := ht
  have hbound : s+1+t ≤ actualLiteralProbeTime d := by
    unfold actualLiteralProbeTime
    change _ ≤ 3*(pair x x).length+34+2*literalFuel d+x.length.bits.length+
      clearWorkTimeBound x.length.bits.length+nativePhysicalProbeTime x x (literalFuel d)
    omega
  exact ⟨phase2Wrap placedPairedFuelTM clearThenPhysicalProbeTM c,s+1+t,hbound,hf,
    congrArg Sum.inr hch,hpost⟩

#print axioms actualLiteralProbe_run

/-- No successful-probe premise remains on the intended compiler image:
the actual unpadded prefix supplies its own canonical checkpoint. -/
theorem actualLiteralProbe_for_compiler {k : Nat} (D : TM k) :
    let M := nativePackedCompilerTM D
    let d := M.descOfTM
    let x := encodeDesc d
    ∃ (q : Cfg 1 (decodeDesc x).toTM.Q) (c : Cfg 10 actualLiteralProbeTM.Q) (t : Nat),
      q.state.val = (rawCompilerCheckpoint D []).state.val ∧
      t ≤ actualLiteralProbeTime d ∧
      actualLiteralProbeTM.reachesIn t (actualLiteralProbeTM.initCfg (pair x x)) c ∧
      actualLiteralProbeTM.halted c ∧ nativeProbeLoopPost x q c.input
        (fun i => c.work (Fin.castAdd 3 i)) c.output := by
  dsimp only
  let M := nativePackedCompilerTM D
  let d := M.descOfTM
  let x := encodeDesc d
  have hd : decodeDesc x = d := decodeDesc_encodeDesc M.descOfTM_wf
  have hregion : TerminatedRegion x :=
    terminatedRegion_encodeDesc_plain M.descOfTM_wf (descOfTM_entries_ne_nil M)
  have he : ∃ q : Cfg 1 (decodeDesc x).toTM.Q,
      (decodeDesc x).toTM.reachesIn (literalFuel d) ((decodeDesc x).toTM.initCfg x) q ∧
      q.state.val = (rawCompilerCheckpoint D []).state.val := by
    rw [hd]
    exact ⟨rawCompilerCheckpoint D [],rawCompiler_zero_probe D,rfl⟩
  obtain ⟨q,hq,hs⟩ := he
  obtain ⟨c,t,ht,hr,hh,hpost⟩ :=
    actualLiteralProbe_run d hregion q ((probeExact_iff _ _ _ _).mpr hq)
  exact ⟨q,c,t,hs,ht,hr,hh,hpost⟩

#print axioms actualLiteralProbe_for_compiler

end PNPBlueprint.FixedAlternation.NativeSafety
