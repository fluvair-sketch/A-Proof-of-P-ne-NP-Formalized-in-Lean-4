import Complexitylib.Models.TuringMachine.Lift
import Complexitylib.Models.TuringMachine.Placement
import Complexitylib.Models.TuringMachine.Subroutines.ParkRewind
import Complexitylib.Models.TuringMachine.Subroutines.ClearWork

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

/-- The parked blank real output and the fresh blank real output have
the same first retargeted transition, since the redirected machine
ignores the real output and both park it on cell 1. -/
theorem retargetOutput_init_step_eq_parked {n : Nat} (M : TM n) (x : List Bool) :
    M.retargetOutput.step (M.retargetOutput.initCfg x) =
      M.retargetOutput.step (M.retargetCfg (M.initCfg x)) := by
  let c := M.initCfg x
  let R := M.retargetOutput
  let a := R.initCfg x
  let b := M.retargetCfg c
  change R.step a = R.step b
  have hs : a.state = b.state := rfl
  have hi : a.input = b.input := rfl
  have hw : a.work = b.work := by
    funext i
    change Tape.init [] = (if h : i.val<n then c.work ⟨i.val,h⟩ else c.output)
    split <;> rfl
  unfold TM.step
  rw [hs,hi,hw]
  split
  · rfl
  · apply congrArg some
    apply Cfg.ext
    · rfl
    · rfl
    · rfl
    · change (Tape.init []).writeAndMove (readBackWrite Γ.start).toΓ (idleDir Γ.start) =
        ((Tape.init []).move Dir3.right).writeAndMove
          (readBackWrite Γ.blank).toΓ (idleDir Γ.blank)
      let T := (Tape.init []).move Dir3.right
      have hread : T.read = Γ.blank := rfl
      have hstay : T.writeAndMove (readBackWrite T.read).toΓ (idleDir T.read) = T := by
        rw [writeAndMove_readBack _ (by rw [hread]; decide)]
        rw [hread]
        rfl
      change T = T.writeAndMove (readBackWrite T.read).toΓ (idleDir T.read)
      exact hstay.symm

/-- Redirect from actual ordinary initialization and preserve the full
final configuration of each positive native run, not just output bits. -/
theorem retargetOutput_positive_run_exact {n : Nat} (M : TM n) (x : List Bool)
    {t : Nat} {f : Cfg n M.Q} (ht : 0 < t)
    (hr : M.reachesIn t (M.initCfg x) f) :
    M.retargetOutput.reachesIn t (M.retargetOutput.initCfg x) (M.retargetCfg f) := by
  cases hr with
  | zero => omega
  | step hs hrest =>
    have hs' := retargetOutput_step_retargetCfg M (M.initCfg x)
    rw [hs] at hs'
    exact .step ((retargetOutput_init_step_eq_parked M x).trans hs')
      (retargetOutput_reachesIn_retargetCfg_frame M hrest)

#print axioms retargetOutput_positive_run_exact

/-- Tape 5 is the sole overlap between the actual fuel producer placed at
offset 5 and the seven-tape probe. This stock pair of machines parks and
erases that scratch, preserving the actual paired input, clock 6, and
all output/copy scratch tapes 7..9. -/
def clearProbeScratchTM : TM 10 :=
  seqTM (parkRewindWorkTM [5]) (clearWorkTM 5)

theorem clearProbeScratch_hoare (b : List Bool) (I : Tape) (W : Fin 10 → Tape) (O : Tape)
    (hI : Parked I) (hO : Parked O) (hW : ∀ i, Parked (W i))
    (hzI : I.cells 0 = Γ.start) (hzO : O.cells 0 = Γ.start)
    (hzW : ∀ i, (W i).cells 0 = Γ.start)
    (hb : (W 5).cells = (Tape.init (b.map Γ.ofBool)).cells)
    (hh : (W 5).head ≤ b.length+1) :
    clearProbeScratchTM.HoareTime
      (fun inp work out => inp = I ∧ work = W ∧ out = O)
      (fun inp work out => inp = I ∧ work = Function.update W 5 ((Tape.init []).move .right) ∧ out = O)
      (b.length+9+clearWorkTimeBound b.length) := by
  let W' : Fin 10 → Tape := Function.update W 5 ((Tape.init (b.map Γ.ofBool)).move .right)
  have hrew := parkRewindWorkTM_hoareTime ([5] : List (Fin 10)) (by simp) (b.length+1)
    (by omega) I W O ⟨hzI,hI.2⟩ (fun i => ⟨hzW i,(hW i).2⟩) ⟨hzO,hO.2⟩
    (by
      intro i him
      have eq : i = 5 := List.mem_singleton.mp him
      simpa [eq] using hh)
  have hmid : (parkRewindWorkTM ([5] : List (Fin 10))).HoareTime
      (fun inp work out => inp = I ∧ work = W ∧ out = O)
      (fun inp work out => inp = I ∧ work = W' ∧ out = O)
      (b.length+8) := by
    refine hrew.consequence (fun _ _ _ h => h) ?_ (by simp; omega)
    rintro inp work out ⟨hi,hw,ho⟩
    refine ⟨hi.trans (parkTape_eq_self hI.1),?_,ho.trans (parkTape_eq_self hO.1)⟩
    rw [hw]
    funext i
    by_cases eq : i = 5
    · subst i
      simp [W',hb]
      rfl
    · simp [W',eq,parkTape_eq_self (hW i).1]
  have hW'p (i : Fin 10) : Parked (W' i) := by
    by_cases eq : i = 5
    · subst i
      simpa [W'] using (show Parked ((Tape.init (b.map Γ.ofBool)).move .right) from
        ⟨Nat.le_refl 1,(Tape.StartInvariant.init_ofBool b).2⟩)
    · simpa [W',eq] using hW i
  have hclean := clearWorkTM_hoareTime_frame (5 : Fin 10) b I W' O
    (by simp [W']) hI (fun i _ => hW'p i) hO
  have hfull := seqTM_hoareTime (parkRewindWorkTM ([5] : List (Fin 10))) (clearWorkTM 5) hmid
    (by
      rintro inp work out ⟨rfl,rfl,rfl⟩
      exact ⟨transitionInput_eq_self hI.read_ne_start,
        funext fun i => transitionTape_eq_self (hW'p i).read_ne_start,
        transitionTape_eq_self hO.read_ne_start⟩) hclean
  refine hfull.consequence (fun _ _ _ h => h) ?_ (by omega)
  rintro inp work out ⟨hi,hw,ho⟩
  refine ⟨hi,?_,ho⟩
  rw [hw]
  funext i
  by_cases eq : i = 5 <;> simp [W',eq]

#print axioms clearProbeScratch_hoare

end PNPBlueprint.FixedAlternation.NativeSafety
