import PNPBlueprint.SingleClockActualPhaseOutput

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

/-- Preserve original M transitions while a private fuel tape reads one.
Upon exhaustion, ordinary deterministic halt occurs without taking another
source step. Initial fuel placement is separately charged. -/
abbrev meterFixedTM {n : Nat} (M : TM n) : TM (n+1) where
  Q := M.Q
  qstart := M.qstart
  qhalt := M.qhalt
  δ := fun q ii ww oo =>
    if ww (Fin.last n) = Γ.one then
      let r := M.δ q ii (fun i => ww (Fin.castSucc i)) oo
      ( r.1,
        fun i => if h : i.val < n then r.2.1 ⟨i.val,h⟩ else Γw.one,
        r.2.2.1,
        r.2.2.2.1,
        fun i => if h : i.val < n then r.2.2.2.2.1 ⟨i.val,h⟩ else .right,
        r.2.2.2.2.2 )
    else
      (M.qhalt,fun i => readBackWrite (ww i),readBackWrite oo,
        idleDir ii,fun i => idleDir (ww i),idleDir oo)
  δ_right_of_start := by
    intro q ii ww oo
    by_cases hF : ww (Fin.last n) = Γ.one
    · simp only [if_pos hF]
      obtain ⟨h1,h2,h3⟩ := M.δ_right_of_start q ii (fun i => ww (Fin.castSucc i)) oo
      refine ⟨h1,fun i hi => ?_,h3⟩
      by_cases h : i.val < n
      · have H : Fin.castSucc (⟨i.val,h⟩ : Fin n) = i := Fin.ext rfl
        rw [dif_pos h]
        exact h2 ⟨i.val,h⟩ (by rw [H]; exact hi)
      · rw [dif_neg h]
    · simp only [if_neg hF]
      exact ⟨idleDir_right_of_start,fun _ => idleDir_right_of_start,idleDir_right_of_start⟩

abbrev meterCfg {n : Nat} {Q : Type} (c : Cfg n Q) (fuel : Tape) : Cfg (n+1) Q :=
  ⟨c.state,c.input,fun i => if h : i.val<n then c.work ⟨i.val,h⟩ else fuel,c.output⟩

theorem meterFixedTM_live_step {n : Nat} (M : TM n) {c f : Cfg n M.Q}
    (fuel : Tape) (hF : fuel.read = Γ.one) (hg : M.step c = some f) :
    (meterFixedTM M).step (meterCfg c fuel) =
      some (meterCfg f (fuel.move .right)) := by
  have halt : c.state ≠ M.qhalt := M.state_ne_qhalt_of_step hg
  unfold TM.step at hg ⊢
  simp only [if_neg halt,Option.some.injEq] at hg
  rw [← hg]
  simp [meterCfg,meterFixedTM,halt,hF]
  congr 1
  congr 1
  funext i
  split
  · rfl
  · have hW : fuel.write Γ.one = fuel := by
      -- Writing back the one under the head does not change its physical tape.
      have h := write_readBack fuel (by rw [hF]; decide)
      simpa [hF,readBackWrite] using h
    simp [Tape.writeAndMove,hW]

def meterFuelAt (fuel : Tape) (i : Nat) : Tape :=
  {fuel with head := fuel.head+i}

private theorem meterFuelAt_right (fuel : Tape) (i : Nat) :
    (meterFuelAt fuel i).move .right = meterFuelAt fuel (i+1) := by
  simp [meterFuelAt,Tape.move,Nat.add_assoc]

theorem meterFixedTM_prefix {n : Nat} (M : TM n)
    {t : Nat} {c f : Cfg n M.Q} (h : M.reachesIn t c f)
    (fuel : Tape) (i : Nat)
    (hF : ∀ j < t, (meterFuelAt fuel (i+j)).read = Γ.one) :
    (meterFixedTM M).reachesIn t (meterCfg c (meterFuelAt fuel i)) (meterCfg f (meterFuelAt fuel (i+t))) := by
  induction h generalizing i with
  | zero => exact .zero
  | @step c c' t f hn ht ih =>
    have h0 : (meterFuelAt fuel i).read = Γ.one := by simpa using hF 0 (by omega)
    have hW := meterFixedTM_live_step M (meterFuelAt fuel i) h0 hn
    rw [meterFuelAt_right] at hW
    have hR := ih (i+1) (fun j hj => by
      rw [show i+1+j = i+(j+1) by omega]
      exact hF (j+1) (by omega))
    rw [show i+(t+1)=i+1+t by omega]
    exact .step hW hR

theorem meterFixedTM_expire {n : Nat} (M : TM n) (c : Cfg n M.Q)
    (fuel : Tape) (h : fuel.read ≠ Γ.one) (halt : ¬ M.halted c) :
    ∃ f, (meterFixedTM M).step (meterCfg c fuel) = some f ∧ (meterFixedTM M).halted f := by
  change c.state ≠ M.qhalt at halt
  unfold TM.step
  simp [meterFixedTM,halt,h]

theorem meterFixedTM_total_on_fuel {k : Nat} (M : TM k) (c : Cfg k M.Q)
    (fuel : Tape) (B : Nat)
    (full : ∀ i < B, (meterFuelAt fuel i).read = Γ.one)
    (empty : (meterFuelAt fuel B).read ≠ Γ.one) :
    ∃ t ≤ B+1, ∃ f, (meterFixedTM M).reachesIn t (meterCfg c (meterFuelAt fuel 0)) f ∧
      (meterFixedTM M).halted f := by
  rcases M.halt_or_run_dichotomy c B with hhalt|hRun
  · obtain ⟨T,f,hB,hR,hH⟩ := hhalt
    have H := meterFixedTM_prefix M hR fuel 0 (fun j hj => by simpa using full j (hj.trans_le hB))
    exact ⟨T,hB.trans (Nat.le_succ _),_,H,hH⟩
  · obtain ⟨f,hR,hH⟩ := hRun
    have H := meterFixedTM_prefix M hR fuel 0 (fun j hj => by simpa using full j hj)
    by_cases hhalt : M.halted f
    · exact ⟨B,Nat.le_succ _,_,H,hhalt⟩
    · have H' : (meterFixedTM M).reachesIn B (meterCfg c (meterFuelAt fuel 0)) (meterCfg f (meterFuelAt fuel B)) := by simpa using H
      obtain ⟨out,edge,hStop⟩ := meterFixedTM_expire M f _ empty hhalt
      exact ⟨B+1,le_rfl,out,(meterFixedTM M).reachesIn_trans H' (.step edge .zero),hStop⟩

def phaseProbeCap (desc : List Bool) : Nat := 6000*(desc.length+1)^4

def phaseProbeFuel (desc : List Bool) : Tape :=
  (Tape.init (List.replicate (phaseProbeCap desc) Γ.one)).move .right

private theorem phaseProbeFuel_read (desc : List Bool) (i : Nat) :
    (meterFuelAt (phaseProbeFuel desc) i).read =
      if i < phaseProbeCap desc then Γ.one else Γ.blank := by
  change (Tape.init (List.replicate (phaseProbeCap desc) Γ.one)).cells (1+i) = _
  rw [show 1+i = i+1 by omega,Tape.init_cells_succ,List.getElem?_replicate]
  split <;> rfl

theorem meteredActualPhase_any_halts (desc : List Bool) :
    ∃ t ≤ phaseProbeCap desc+1, ∃ f,
      (meterFixedTM actualPhaseOutTM).reachesIn t
        (meterCfg (actualPhaseOutTM.initCfg (pair desc desc)) (phaseProbeFuel desc)) f ∧
      (meterFixedTM actualPhaseOutTM).halted f := by
  exact meterFixedTM_total_on_fuel actualPhaseOutTM (actualPhaseOutTM.initCfg (pair desc desc))
    (phaseProbeFuel desc) (phaseProbeCap desc)
    (fun i hi => by rw [phaseProbeFuel_read desc i,if_pos hi])
    (by rw [phaseProbeFuel_read desc (phaseProbeCap desc),if_neg (Nat.lt_irrefl _)]; decide)

theorem meteredActualPhase_canonical_preserves {j : Nat} (D : TM j) :
    let d := (nativePackedCompilerTM D).descOfTM
    let desc := encodeDesc d
    ∃ t ≤ phaseProbeCap desc, ∃ f,
      (meterFixedTM actualPhaseOutTM).reachesIn t
        (meterCfg (actualPhaseOutTM.initCfg (pair desc desc)) (phaseProbeFuel desc)) f ∧
      (meterFixedTM actualPhaseOutTM).halted f ∧
      f.output.HasOutput (Nat.toBits d.w (rawCompilerCheckpoint D []).state.val) := by
  dsimp only
  obtain ⟨f,t,ht,htr,hH,hOut⟩ := actualPhaseOut_canonical_run D
  let desc := encodeDesc (nativePackedCompilerTM D).descOfTM
  have hB : t ≤ phaseProbeCap desc := ht.trans (actualLiteralProbeTime_le_pow _)
  have H := meterFixedTM_prefix actualPhaseOutTM htr (phaseProbeFuel desc) 0 (by
    intro i hi
    rw [phaseProbeFuel_read,if_pos (by omega : 0+i < phaseProbeCap desc)])
  exact ⟨t,hB,_,H,hH,hOut⟩

end PNPBlueprint.FixedAlternation.NativeSafety