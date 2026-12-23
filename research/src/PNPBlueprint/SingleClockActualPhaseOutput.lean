import PNPBlueprint.SingleClockActualProbePhaseWord

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

/-- Physically exchange a work tape with the output tape. This does not copy
an unbounded tape or parse a machine's noncomputable state numbering. -/
abbrev exposeProbeWork {n : Nat} (M : TM n) (i : Fin n) : TM n where
  Q := M.Q
  qstart := M.qstart
  qhalt := M.qhalt
  δ := fun q a work out =>
    let r := M.δ q a (fun j => if j=i then out else work j) (work i)
    (r.1, fun j => if j=i then r.2.2.1 else r.2.1 j, r.2.1 i,
      r.2.2.2.1,fun j => if j=i then r.2.2.2.2.2 else r.2.2.2.2.1 j, r.2.2.2.2.1 i)
  δ_right_of_start := by
    intro q a W O
    obtain ⟨hI,hW,hO⟩ := M.δ_right_of_start q a
      (fun j => if j=i then O else W j) (W i)
    dsimp only
    refine ⟨hI,fun j h => ?_,fun h => hW i (by simpa using h)⟩
    by_cases he : j=i
    · subst j
      simpa using hO h
    · simpa [he] using hW j (by simpa [he] using h)

abbrev exposeProbeCfg {n : Nat} {Q : Type} (i : Fin n) (c : Cfg n Q) : Cfg n Q :=
  ⟨c.state,c.input,fun j => if j=i then c.output else c.work j,c.work i⟩

theorem exposeProbeWork_step {n : Nat} (M : TM n) (i : Fin n) (c : Cfg n M.Q) :
    (exposeProbeWork M i).step (exposeProbeCfg i c) =
      (M.step c).map (exposeProbeCfg i) := by
  have hW : (fun j : Fin n => if j=i then (exposeProbeCfg i c).output.read
      else ((exposeProbeCfg i c).work j).read) = fun j => (c.work j).read := by
    funext j
    by_cases h : j=i <;> simp [exposeProbeCfg,h]
  have hO : ((exposeProbeCfg i c).work i).read = c.output.read := by simp [exposeProbeCfg]
  by_cases hq : c.state=M.qhalt
  · simp [TM.step,exposeProbeWork,exposeProbeCfg,hq]
  · unfold TM.step
    have hq' : ¬ (exposeProbeCfg i c).state = (exposeProbeWork M i).qhalt := hq
    rw [if_neg hq',if_neg hq]
    dsimp only [Option.map, exposeProbeWork]
    rw [hW,hO]
    congr 1
    unfold exposeProbeCfg
    dsimp only
    congr 1
    funext j
    by_cases h : j=i <;> simp [h]

theorem exposeProbeWork_reachesIn {n : Nat} (M : TM n) (i : Fin n)
    {t : Nat} {c f : Cfg n M.Q} (h : M.reachesIn t c f) :
    (exposeProbeWork M i).reachesIn t (exposeProbeCfg i c) (exposeProbeCfg i f) := by
  induction h with
  | zero => exact .zero
  | step hs hr ih =>
    exact .step (by rw [exposeProbeWork_step,hs]; rfl) ih

theorem exposeProbeCfg_init {n : Nat} (M : TM n) (i : Fin n) (x : List Bool) :
    exposeProbeCfg i (M.initCfg x) = (exposeProbeWork M i).initCfg x := by
  unfold exposeProbeCfg TM.initCfg
  dsimp only [exposeProbeWork]
  congr 1
  funext j
  split <;> rfl

def actualPhaseOutTM : TM 10 :=
  exposeProbeWork actualLiteralProbeTM (Fin.castAdd 3 (Fin.castAdd 1 stT))

private theorem tapeOut_from_holdsExact (t : Tape) (b : List Bool)
    (h : t.HoldsExact (bitsToSyms b)) : t.HasOutput b := by
  refine ⟨fun i hi => ?_,h.cells_ge (by simpa [bitsToSyms_length])⟩
  have H := h.cells_lt (i:=i) (by simpa [bitsToSyms_length] using hi)
  rw [H]
  simp only [bitsToSyms,List.getElem_map]
  cases b[i] <;> rfl

/-- One concrete native machine exposes the true phase string in its actual
output tape on the genuine compiler input, at exactly the original probe
time. No per-source D machine/witness is added. -/
theorem actualPhaseOut_canonical_run {j : Nat} (D : TM j) :
    let M := nativePackedCompilerTM D
    let d := M.descOfTM
    let x := encodeDesc d
    ∃ (c : Cfg 10 actualPhaseOutTM.Q) (t : Nat),
      t ≤ actualLiteralProbeTime d ∧
      actualPhaseOutTM.reachesIn t (actualPhaseOutTM.initCfg (pair x x)) c ∧
      actualPhaseOutTM.halted c ∧
      c.output.HasOutput (Nat.toBits d.w (rawCompilerCheckpoint D []).state.val) := by
  dsimp only
  let d := (nativePackedCompilerTM D).descOfTM
  let i : Fin 10 := Fin.castAdd 3 (Fin.castAdd 1 stT)
  obtain ⟨q,c,t,hq,ht,hr,hh,hp⟩ := actualLiteralProbe_for_compiler D
  have hold := canonicalProbeStateTape_holds d (TM.descOfTM_wf (nativePackedCompilerTM D))
    q c.input c.output (fun j => c.work (Fin.castAdd 3 j)) hp
  have H := exposeProbeWork_reachesIn actualLiteralProbeTM i hr
  have E := exposeProbeCfg_init actualLiteralProbeTM i (pair (encodeDesc d) (encodeDesc d))
  change (exposeProbeWork actualLiteralProbeTM i).reachesIn t (exposeProbeCfg i (actualLiteralProbeTM.initCfg (pair (encodeDesc d) (encodeDesc d)))) (exposeProbeCfg i c) at H
  rw [E] at H
  refine ⟨exposeProbeCfg i c,t,ht,H,hh,?_⟩
  change (c.work i).HasOutput _
  rw [← hq]
  exact tapeOut_from_holdsExact _ _ hold.1

private theorem groupPairs_le_rawLen (x : List Bool) : (groupPairs x).length ≤ x.length := by
  match x with
  | [] => simp [groupPairs]
  | [a] => simp [groupPairs]
  | a::b::xs =>
    have H := groupPairs_le_rawLen xs
    simp [groupPairs]
    omega

theorem actualLiteralProbeTime_le_pow (d : TMDesc) :
    actualLiteralProbeTime d ≤ 6000*((encodeDesc d).length+1)^4 := by
  let x := encodeDesc d
  let n := x.length
  let V := literalFuel d
  have hn : n < 2^(n+1) := (Nat.lt_pow_self (n:=n) (a:=2) (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hb : n.bits.length ≤ n+1 := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr hn
  have hG : (groupPairs x).length ≤ n := groupPairs_le_rawLen x
  have hb1 : n.size ≤ n+1 := by simpa only [← Nat.size_eq_bits_len] using hb
  have hv : V ≤ 16*(n+1)^2 := by
    have H := binaryLengthTime_le n
    have hmul : n*(2*n.size+4) ≤ n*(2*(n+1)+4) :=
      Nat.mul_le_mul_left _ (by omega)
    change nativePackedPrepCost n n n.bits.length ≤ _
    unfold nativePackedPrepCost
    nlinarith
  have hB : (V+1)*(240*(n+1)^2+10) ≤ 4250*(n+1)^4 := by
    have hL : V+1 ≤ 17*(n+1)^2 := by nlinarith
    have hR : 240*(n+1)^2+10 ≤ 250*(n+1)^2 := by nlinarith
    calc
      _ ≤ (17*(n+1)^2)*(250*(n+1)^2) := Nat.mul_le_mul hL hR
      _ = _ := by ring
  have hsmall : (n+1)^2 ≤ (n+1)^4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  unfold actualLiteralProbeTime
  change 3*(pair x x).length+34+2*V+n.bits.length+clearWorkTimeBound n.bits.length+
    nativePhysicalProbeTime x x V ≤ _
  unfold nativePhysicalProbeTime clearWorkTimeBound
  rw [pair_length]
  change 3*(2*n+2+n)+34+2*V+n.bits.length+(2*n.bits.length+5)+
    (4*(2*n+2+n)+4*(groupPairs x).length+24+1+(V+3)+1+
      (V+1)*(240*(n+1)^2+10)) ≤ 6000*(n+1)^4
  nlinarith

end PNPBlueprint.FixedAlternation.NativeSafety
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.exposeProbeWork_step
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.actualPhaseOut_canonical_run
#print axioms PNPBlueprint.FixedAlternation.NativeSafety.actualLiteralProbeTime_le_pow
