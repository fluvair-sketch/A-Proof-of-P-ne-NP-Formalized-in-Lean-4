import PNPBlueprint.SingleClockActualPhaseMeteredWord
import CoastPacket

/-!
Generalize the owner archive's metered phase result from the native
compiler image to well-formed parked descriptors. This time the
actual old ten- and eleven-tape machines are used in the statement.
-/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode Complexity.TM.UTMBody
open PNPBlueprint.FixedAlternation.NativeSafety
open Coast.Native (Park short N wires deadline checkpoint)
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}

structure Starts (D : TMDesc) : Prop where
  legal : D.WF
  live : D.entries≠[]
  stationary : Park D.toTM

theorem checkpoint_probe (h : Starts D) :
    let x := encodeDesc D
    ∃ (q : Cfg 1 (decodeDesc x).toTM.Q) (c : Cfg 10 actualLiteralProbeTM.Q) (t : ℕ),
      q.state.val = D.toTM.qstart.val ∧ t ≤ actualLiteralProbeTime D ∧
      actualLiteralProbeTM.reachesIn t (actualLiteralProbeTM.initCfg (pair x x)) c ∧
      actualLiteralProbeTM.halted c ∧ nativeProbeLoopPost x q c.input
        (fun i => c.work (Fin.castAdd 3 i)) c.output := by
  dsimp only
  let x := encodeDesc D
  have hd : decodeDesc x = D := decodeDesc_encodeDesc h.legal
  obtain ⟨region,probe⟩ := Coast.Native.literal h.legal h.live h.stationary
  have v : ∃ q : Cfg 1 (decodeDesc x).toTM.Q,
      (decodeDesc x).toTM.reachesIn (literalFuel D) ((decodeDesc x).toTM.initCfg x) q ∧
      q.state.val = D.toTM.qstart.val := by
    rw [hd]
    obtain ⟨q,r,e⟩ := probe (literalFuel D)
    exact ⟨q,(Coast.Native.probeExact_iff _ _ _ _).mp r,congrArg Fin.val e⟩
  obtain ⟨q,r,a⟩ := v
  obtain ⟨c,n,l,t,j,p⟩ := actualLiteralProbe_run D region q ((probeExact_iff _ _ _ _).mpr r)
  exact ⟨q,c,n,a,l,t,j,p⟩

/- Source: SingleClockActualPhaseOutput.lean, lines 71–77
   Original bodies, local namespace. -/
private theorem tapeOut_from_holdsExact (t : Tape) (b : List Bool)
    (h : t.HoldsExact (bitsToSyms b)) : t.HasOutput b := by
  refine ⟨fun i hi => ?_,h.cells_ge (by simpa [bitsToSyms_length])⟩
  have H := h.cells_lt (i:=i) (by simpa [bitsToSyms_length] using hi)
  rw [H]
  simp only [bitsToSyms,List.getElem_map]
  cases b[i] <;> rfl


theorem physical (h : Starts D) :
    let x := encodeDesc D
    ∃ (c : Cfg 10 actualPhaseOutTM.Q) (t : ℕ),
      t ≤ actualLiteralProbeTime D ∧
      actualPhaseOutTM.reachesIn t (actualPhaseOutTM.initCfg (pair x x)) c ∧
      actualPhaseOutTM.halted c ∧ c.output.HasOutput (Nat.toBits D.w D.toTM.qstart.val) := by
  dsimp only
  let i : Fin 10 := Fin.castAdd 3 (Fin.castAdd 1 stT)
  obtain ⟨q,c,t,hq,ht,hr,hh,hp⟩ := checkpoint_probe h
  have hold := canonicalProbeStateTape_holds D h.legal q c.input c.output
    (fun j => c.work (Fin.castAdd 3 j)) hp
  have H := exposeProbeWork_reachesIn actualLiteralProbeTM i hr
  have E := exposeProbeCfg_init actualLiteralProbeTM i (pair (encodeDesc D) (encodeDesc D))
  change (exposeProbeWork actualLiteralProbeTM i).reachesIn t
    (exposeProbeCfg i (actualLiteralProbeTM.initCfg (pair (encodeDesc D) (encodeDesc D))))
    (exposeProbeCfg i c) at H
  rw [E] at H
  refine ⟨_,t,ht,H,hh,?_⟩
  change (c.work i).HasOutput _
  rw [←hq]
  exact tapeOut_from_holdsExact _ _ hold.1

/- Source: SingleClockActualPhaseMeter.lean, lines 116–121
   Original bodies, local namespace. -/
private theorem replay_fuel (desc : List Bool) (i : Nat) :
    (meterFuelAt (phaseProbeFuel desc) i).read =
      if i < phaseProbeCap desc then Γ.one else Γ.blank := by
  change (Tape.init (List.replicate (phaseProbeCap desc) Γ.one)).cells (1+i) = _
  rw [show 1+i = i+1 by omega,Tape.init_cells_succ,List.getElem?_replicate]
  split <;> rfl

theorem metered (h : Starts D) :
    actualMeteredPhaseWord (encodeDesc D)=Nat.toBits D.w D.toTM.qstart.val := by
  let M := meterFixedTM actualPhaseOutTM
  let x := encodeDesc D
  obtain ⟨t,_,f,r,s,y⟩ := actualMeteredPhaseWord_spec x
  obtain ⟨g,n,l,a,b,p⟩ := physical h
  have k : n≤phaseProbeCap x := l.trans (actualLiteralProbeTime_le_pow D)
  have H := meterFixedTM_prefix actualPhaseOutTM a (phaseProbeFuel x) 0 (by
    intro i hi
    rw [replay_fuel,ite_eq_left (by omega : 0+i < phaseProbeCap x)])
  have ht : t=n := Nat.le_antisymm (M.reachesIn_le_halt r H b) (M.reachesIn_le_halt H r s)
  subst n
  have e := TM.reachesIn_right_unique r H
  rw [e] at y
  exact output_word_unique _ y p

theorem phase (h : Starts D) :
    (actualMeteredPhaseWord (encodeDesc D)).length≤wires D ∧
    Nat.fromBits (actualMeteredPhaseWord (encodeDesc D))=D.toTM.qstart.val := by
  rw [metered h,Nat.length_toBits]
  exact ⟨(Coast.Native.state_fits _).le,Nat.fromBits_toBits (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
end
end KnotRoundTrip.Next.Shore
