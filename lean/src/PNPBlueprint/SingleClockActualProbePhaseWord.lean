import PNPBlueprint.SingleClockActualLiteralProbe
import PNPBlueprint.SingleClockFixedNativeAlternationFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

def readPhaseTape (width : Nat) (t : Tape) : List Bool :=
  (List.range width).map (fun i => decide (t.cells (i+1) = Γ.one))

private theorem readPhaseTape_holds (word : List Bool) (t : Tape)
    (h : t.HoldsExact (bitsToSyms word)) :
    readPhaseTape word.length t = word := by
  have hL : (readPhaseTape word.length t).length = word.length := by simp [readPhaseTape]
  apply List.ext_get hL
  intro i hA hi
  have hm : i < (bitsToSyms word).length := by simpa [bitsToSyms_length] using hi
  have hv := h.cells_lt hm
  change (readPhaseTape word.length t)[i] = word[i]
  simp only [readPhaseTape,List.getElem_map,List.getElem_range,hv,bitsToSyms]
  cases word[i] <;> rfl

private theorem rawHaltField_exact (d : TMDesc) :
    qhaltField (groupPairs (encodeDesc d)) = bitsToSyms (Nat.toBits d.w d.qhalt) := by
  unfold qhaltField encodeDesc
  rw [groupPairs_flatMap_encode]
  have hassoc : d.syms =
      bitsToSyms (Nat.toBits d.w d.qstart) ++ Γw.blank ::
      (bitsToSyms (Nat.toBits d.w d.qhalt) ++ Γw.blank ::
        ((d.entries.flatMap fun e => e.syms d.w ++ [Γw.blank]) ++ [Γw.blank])) := by
    simp [TMDesc.syms,List.append_assoc]
  rw [hassoc,takeField_append (fun s hs => bitsToSyms_ne_blank hs)]
  dsimp only
  rw [takeField_append (fun s hs => bitsToSyms_ne_blank hs)]

theorem canonicalProbeStateTape_holds (d : TMDesc) (wf : d.WF)
    (q : Cfg 1 (decodeDesc (encodeDesc d)).toTM.Q) (I O : Tape) (work : Fin 7 → Tape)
    (h : nativeProbeLoopPost (encodeDesc d) q I work O) :
    (work (Fin.castAdd 1 stT)).HoldsExact (bitsToSyms (Nat.toBits d.w q.state.val)) ∧
      q.state.val < 2^d.w := by
  have he : decodeDesc (encodeDesc d) = d := decodeDesc_encodeDesc wf
  rcases h.1.state with ⟨hfit,hheld⟩ | ⟨hq,hheld⟩
  · let qv := q.state.val
    change qv < 2^(decodeDesc (encodeDesc d)).w at hfit
    change (work (Fin.castAdd 1 stT)).HoldsExact
      (bitsToSyms (Nat.toBits (decodeDesc (encodeDesc d)).w qv)) at hheld
    rw [congrArg TMDesc.w he] at hfit hheld
    exact ⟨hheld,hfit⟩
  · have hval : q.state.val = d.qhalt := by
      rw [hq]
      change min (decodeDesc (encodeDesc d)).qhalt (2^(decodeDesc (encodeDesc d)).w) = d.qhalt
      rw [congrArg TMDesc.w he,congrArg TMDesc.qhalt he,Nat.min_eq_left wf.qhalt_lt.le]
    rw [rawHaltField_exact] at hheld
    rw [hval]
    exact ⟨hheld,wf.qhalt_lt⟩

theorem canonicalProbeStateTape_exact (d : TMDesc) (wf : d.WF)
    (q : Cfg 1 (decodeDesc (encodeDesc d)).toTM.Q) (I O : Tape) (work : Fin 7 → Tape)
    (h : nativeProbeLoopPost (encodeDesc d) q I work O) :
    readPhaseTape d.w (work (Fin.castAdd 1 stT)) = Nat.toBits d.w q.state.val ∧
      q.state.val < 2^d.w := by
  obtain ⟨held,fit⟩ := canonicalProbeStateTape_holds d wf q I O work h
  exact ⟨by simpa only [Nat.length_toBits] using readPhaseTape_holds _ _ held,fit⟩

/-- The exact bounded literal probe exposes the true phase from an actual
physical tape, not a chosen state dictionary. The theorem deliberately
does not identify a function- or time-total transducer off the compiler image. -/
theorem actualLiteralProbe_reads_phase {j : Nat} (D : TM j) :
    let M := nativePackedCompilerTM D
    let d := M.descOfTM
    let x := encodeDesc d
    ∃ (c : Cfg 10 actualLiteralProbeTM.Q) (t : Nat),
      t ≤ actualLiteralProbeTime d ∧
      actualLiteralProbeTM.reachesIn t (actualLiteralProbeTM.initCfg (pair x x)) c ∧
      actualLiteralProbeTM.halted c ∧
      readPhaseTape d.w (c.work (Fin.castAdd 3 (Fin.castAdd 1 stT))) =
        Nat.toBits d.w (rawCompilerCheckpoint D []).state.val := by
  dsimp only
  obtain ⟨q,c,t,hqt,ht,hr,hh,hp⟩ := actualLiteralProbe_for_compiler D
  obtain ⟨hread,_⟩ := canonicalProbeStateTape_exact _ (TM.descOfTM_wf (nativePackedCompilerTM D))
    q c.input c.output (fun i => c.work (Fin.castAdd 3 i)) hp
  exact ⟨c,t,ht,hr,hh,hread.trans (congrArg (Nat.toBits _) hqt)⟩

open Cobham in
private theorem exactSuccFuel_unary {n : List Bool → Nat} (hn : UnaryFn n) :
    UnaryFn (fun z => binarySuccTime (n z)+2) := by
  have h := UnaryFn.leadingTrueLength (bits_mem_FP hn)
  have formula (b : List Bool) : BinarySucc.steps b = 2*((b.takeWhile id).length+1) := by
    induction b with
    | nil => rfl
    | cons a b ih =>
      cases a <;> simp [BinarySucc.steps,List.takeWhile_cons,ih] <;> omega
  exact ((((UnaryFn.const 2).mul (h.add (UnaryFn.const 1)))).add (UnaryFn.const 2)).of_eq
    (fun z => by simp [binarySuccTime,formula])

private theorem exact_forInputLoop_sum (f : Nat → Nat) (v n : Nat) :
    forInputLoopTime f v n = 1+∑ i ∈ Finset.range n, (f (v+i)+2) := by
  induction n generalizing v with
  | zero => simp [forInputLoopTime]
  | succ n ih =>
    rw [forInputLoopTime,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have h : (∑ i ∈ Finset.range n, (f (v+1+i)+2)) =
        ∑ i ∈ Finset.range n, (f (v+(i+1))+2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show v+1+i = v+(i+1) by omega]
    rw [h]
    omega

open Cobham in
theorem literalNativePrepFuel_unary {desc : List Bool → List Bool} (hd : desc ∈ FP) :
    UnaryFn (fun z => nativePackedPrepCost (desc z).length (desc z).length (desc z).length.bits.length) := by
  let N := UnaryFn.length hd
  let b := UnaryFn.length (bits_mem_FP N)
  have hl : UnaryFn (fun z => binaryLengthTime (desc z).length) := by
    have h := N.sum (exactSuccFuel_unary UnaryFn.index)
    exact ((UnaryFn.const 2).add h).of_eq (fun z => by
      unfold binaryLengthTime binaryLengthLoopTime
      rw [exact_forInputLoop_sum]
      simp <;> omega)
  let c := UnaryFn.const
  refine ((hl.add (c 1)).add
    ((N.add (c 3)).add ((c 1).add ((((c 2).mul N).add (c 2)).add ((c 1).add (b.add (c 1))))))).of_eq ?_
  intro z
  unfold nativePackedPrepCost
  omega

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.canonicalProbeStateTape_holds
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.canonicalProbeStateTape_exact
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.actualLiteralProbe_reads_phase
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.literalNativePrepFuel_unary
