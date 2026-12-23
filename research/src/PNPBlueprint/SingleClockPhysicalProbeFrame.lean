import PNPBlueprint.SingleClockPhysicalExactProbe
import PNPBlueprint.SingleClockProbeLayout

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

def clearThenPhysicalProbeTM : TM 10 :=
  seqTM clearProbeScratchTM (nativePhysicalProbeTM.liftTM 3)

/-- Actual two-phase transition from the fixed placed layout into the
seven-work-tape probe. Scratch 5 alone is erased. The probe runs in
work slots 0..6 and ignores (and preserves exactly) real slots 7..9. -/
theorem clearThenPhysicalProbe_hoare
    (d : List Bool) (hregion : TerminatedRegion d) (V : Nat) (hV : 1 ≤ V)
    (q : Cfg 1 (decodeDesc d).toTM.Q)
    (hq : probeExact (decodeDesc d).toTM V ((decodeDesc d).toTM.initCfg d) = some q)
    (b : List Bool) (I : Tape) (W : Fin 10 → Tape) (O : Tape)
    (hI : I = (Tape.init ((pair d d).map Γ.ofBool)).move .right)
    (hO : O = (Tape.init []).move .right)
    (hW : ∀ i, Parked (W i)) (hzW : ∀ i, (W i).cells 0 = Γ.start)
    (hblank : ∀ (i : Fin 10), i.val < 5 → W i = (Tape.init []).move .right)
    (h5 : (W 5).cells = (Tape.init (b.map Γ.ofBool)).cells)
    (h5h : (W 5).head ≤ b.length+1)
    (h6 : W 6 = regTape V) :
    clearThenPhysicalProbeTM.HoareTime
      (fun inp work out => inp = I ∧ work = W ∧ out = O)
      (fun inp work out => nativeProbeLoopPost d q inp (fun i => work (Fin.castAdd 3 i)) out ∧
        ∀ j : Fin 3, work (Fin.natAdd 7 j) = W (Fin.natAdd 7 j))
      (b.length+10+clearWorkTimeBound b.length+nativePhysicalProbeTime d d V) := by
  let W' : Fin 10 → Tape := Function.update W 5 ((Tape.init []).move .right)
  have hpI : Parked I := by
    rw [hI]
    exact ⟨Nat.le_refl 1,(Tape.StartInvariant.init_ofBool _).2⟩
  have hpO : Parked O := by
    rw [hO]
    exact ⟨Nat.le_refl 1,(Tape.StartInvariant.init_ofBool []).2⟩
  have hclean := clearProbeScratch_hoare b I W O hpI hpO hW
    (by rw [hI]; rfl) (by rw [hO]; rfl) hzW h5 h5h
  have hWP : ∀ i, Parked (W' i) := by
    intro i
    by_cases hei : i = 5
    · rw [hei,show W' 5 = (Tape.init []).move .right by simp [W']]
      exact ⟨Nat.le_refl 1,(Tape.StartInvariant.init_ofBool []).2⟩
    · simpa [W',hei] using hW i
  have hwh : ∀ i : Fin 6, W' (Fin.castAdd 3 (Fin.castAdd 1 i)) = (Tape.init []).move .right := by
    intro i
    fin_cases i
    all_goals first | (simp [W']; apply hblank; decide) | (simp [W'])
  have hclk : W' (Fin.castAdd 3 clkT) = regTape V := by
    change W' 6 = regTape V
    simp [W',h6]
  have hcopy (j : Fin 3) : W' (Fin.natAdd 7 j) = W (Fin.natAdd 7 j) := by
    have hx : Fin.natAdd 7 j ≠ (5 : Fin 10) := by
      intro he
      have h := congrArg Fin.val he
      simp at h <;> omega
    simp [W',hx]
  have ho' : (O.cells = (Tape.init []).cells) ∧ O.head = 1 := by rw [hO]; exact ⟨rfl,rfl⟩
  have hI' : I.cells = (Tape.init ((pair d d).map Γ.ofBool)).cells ∧ I.head = 1 := by
    rw [hI]; exact ⟨rfl,rfl⟩
  have hpre : clockedUtmPre d d V I (fun i => W' (Fin.castAdd 3 i)) O :=
    ⟨hI'.1,hI'.2,hwh,hclk,ho'.1,ho'.2⟩
  have hprobe := liftTM_hoareTime_frame nativePhysicalProbeTM (fun j : Fin 3 => W (Fin.natAdd 7 j))
    (fun j => ⟨(hW _).1,(hW _).read_ne_start⟩)
    (nativePhysicalProbe_from_bits d d hregion V hV q hq)
  refine (seqTM_hoareTime clearProbeScratchTM (nativePhysicalProbeTM.liftTM 3)
    hclean ?_ hprobe).mono_bound (by omega)
  rintro inp work out ⟨rfl,rfl,rfl⟩
  rw [transitionInput_eq_self hpI.read_ne_start,transitionTape_eq_self hpO.read_ne_start,
    show (fun i => transitionTape (W' i)) = W' from funext fun i => transitionTape_eq_self (hWP i).read_ne_start]
  exact ⟨hpre,hcopy⟩

#print axioms clearThenPhysicalProbe_hoare
end PNPBlueprint.FixedAlternation.NativeSafety
