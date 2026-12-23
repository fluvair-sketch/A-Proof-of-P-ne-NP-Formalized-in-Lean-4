import PNPBlueprint.SingleClockActualPhaseMeter

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

theorem any_started_blank_bounded_output (t : Tape) (hw : t.StartInvariant)
    (blank : ∃ n, t.cells (n+1) = Γ.blank) :
    ∃ w : List Bool, t.HasOutput w := by
  classical
  let m := Nat.find blank
  let w := (List.range m).map (fun j => decide (t.cells (j+1) = Γ.one))
  have hlen : w.length = m := by simp [w]
  refine ⟨w,⟨?_,?_⟩⟩
  · intro i hi
    have ht : i < m := hlen ▸ hi
    have bn : t.cells (i+1) ≠ Γ.blank := fun h => Nat.find_min blank ht h
    have sn := hw.2 (i+1) (by omega)
    simp only [w,List.getElem_map,List.getElem_range]
    cases e : t.cells (i+1) <;> simp_all [Γ.ofBool]
  · rw [hlen]
    exact Nat.find_spec blank

theorem output_word_unique (t : Tape) {u v : List Bool} (hu : t.HasOutput u) (hv : t.HasOutput v) :
    u = v := by
  have hl : u.length = v.length := by
    by_contra hh
    rcases Nat.lt_or_gt_of_ne hh with h1|h2
    · have he := hv.1 u.length h1
      rw [hu.2] at he
      cases e : v[u.length] <;> simp [e,Γ.ofBool] at he
    · have he := hu.1 v.length h2
      rw [hv.2] at he
      cases e : u[v.length] <;> simp [e,Γ.ofBool] at he
  apply List.ext_get hl
  intro i hi hj
  have h := (hu.1 i hi).symm.trans (hv.1 i hj)
  change u[i] = v[i]
  cases e : u[i] <;> cases g : v[i] <;> simp_all [Γ.ofBool]

theorem meteredActualPhase_any_has_word (desc : List Bool) :
    ∃ t ≤ phaseProbeCap desc+1, ∃ f,
      (meterFixedTM actualPhaseOutTM).reachesIn t
        (meterCfg (actualPhaseOutTM.initCfg (pair desc desc)) (phaseProbeFuel desc)) f ∧
      (meterFixedTM actualPhaseOutTM).halted f ∧ ∃ y : List Bool, f.output.HasOutput y := by
  obtain ⟨t,ht,f,hr,hh⟩ := meteredActualPhase_any_halts desc
  let cfg := meterCfg (actualPhaseOutTM.initCfg (pair desc desc)) (phaseProbeFuel desc)
  have hrun : (meterFixedTM actualPhaseOutTM).reachesIn t cfg f := hr
  have hpI : cfg.input.StartInvariant := Tape.StartInvariant.init_ofBool _
  have hpO : cfg.output.StartInvariant := Tape.StartInvariant.init_ofBool []
  have hpW (i : Fin 11) : (cfg.work i).StartInvariant := by
    unfold cfg meterCfg
    dsimp only
    split
    · exact Tape.StartInvariant.init_ofBool []
    · unfold phaseProbeFuel
      have H : List.replicate (phaseProbeCap desc) Γ.one =
          (List.replicate (phaseProbeCap desc) true).map Γ.ofBool := by simp [Γ.ofBool]
      rw [H]
      exact (Tape.StartInvariant.init_ofBool _).move .right
  obtain ⟨_,_,keep⟩ := reachesIn_startInvariant hrun hpI hpW hpO
  have blank : f.output.cells (t+1) = Γ.blank := by
    rw [Complexity.TM.UTMBody.reachesIn_output_cells_far hrun _ (by change 0+t<t+1; omega)]
    exact Tape.init_nil_cells_succ t
  exact ⟨t,ht,f,hr,hh,any_started_blank_bounded_output _ keep ⟨t,blank⟩⟩

private theorem each_meter_word (desc : List Bool) : ∃ y : List Bool, ∃ t ≤ phaseProbeCap desc+1,
    ∃ f, (meterFixedTM actualPhaseOutTM).reachesIn t
        (meterCfg (actualPhaseOutTM.initCfg (pair desc desc)) (phaseProbeFuel desc)) f ∧
      (meterFixedTM actualPhaseOutTM).halted f ∧ f.output.HasOutput y := by
  obtain ⟨t,ht,f,hr,hh,y,hy⟩ := meteredActualPhase_any_has_word desc
  exact ⟨y,t,ht,f,hr,hh,hy⟩

/-- The globally defined output of the physically metered stage, with an
arbitrary malformed input still halting. Front-end boot is separate. -/
noncomputable def actualMeteredPhaseWord (desc : List Bool) : List Bool :=
  Classical.choose (each_meter_word desc)

theorem actualMeteredPhaseWord_spec (desc : List Bool) :
    ∃ t ≤ phaseProbeCap desc+1,
      ∃ f, (meterFixedTM actualPhaseOutTM).reachesIn t
          (meterCfg (actualPhaseOutTM.initCfg (pair desc desc)) (phaseProbeFuel desc)) f ∧
        (meterFixedTM actualPhaseOutTM).halted f ∧ f.output.HasOutput (actualMeteredPhaseWord desc) :=
  Classical.choose_spec (each_meter_word desc)

theorem actualMeteredPhaseWord_canonical {j : Nat} (D : TM j) :
    let raw := fixedNativeDesc D
    actualMeteredPhaseWord (encodeDesc raw) =
      Nat.toBits raw.w (rawCompilerCheckpoint D []).state.val := by
  dsimp only
  let M := meterFixedTM actualPhaseOutTM
  let desc := encodeDesc (fixedNativeDesc D)
  obtain ⟨t,_,f,hr,hh,ho⟩ := actualMeteredPhaseWord_spec desc
  obtain ⟨t',_,f',hr',hh',ho'⟩ := meteredActualPhase_canonical_preserves D
  have ht : t=t' := Nat.le_antisymm (M.reachesIn_le_halt hr hr' hh') (M.reachesIn_le_halt hr' hr hh)
  subst t'
  have e : f = f' := TM.reachesIn_right_unique hr hr'
  subst f'
  exact output_word_unique _ ho ho'

end PNPBlueprint.FixedAlternation.NativeSafety