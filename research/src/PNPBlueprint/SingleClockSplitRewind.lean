import Complexitylib.Models.TuringMachine.Subroutines.ParkRewind
import Complexitylib.Models.TuringMachine.Subroutines.PairSplit
import Mathlib.Tactic.FinCases
namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM
def splitStartedTape (x : List Bool) : Tape :=
  (Tape.init (x.map Γ.ofBool)).move .right
/-- Production narrow layout: work tapes 0 and 1 remain blank, tape 2
is the actual first component, tape 3 is the untouched second copy. The
raw paired input is restored to the normal started head after parsing. -/
def splitRewindLiteralTM : TM 4 :=
  seqTM (pairSplitCoreTM 2 3) (parkRewindTM [2])

private theorem inputBits_cells_of_prefix {t : Tape} {x : List Bool}
    (h0 : t.cells 0 = Γ.start)
    (hdata : ∀ j (h : j < x.length), t.cells (j+1) = Γ.ofBool (x[j]'h))
    (htail : ∀ j, x.length ≤ j → t.cells (j+1) = Γ.blank) :
    t.cells = (Tape.init (x.map Γ.ofBool)).cells := by
  funext i
  cases i with
  | zero => simpa [Tape.init] using h0
  | succ j =>
    by_cases h : j < x.length
    · rw [hdata j h]
      simp [Tape.init,List.getElem?_eq_getElem h]
    · rw [htail j (Nat.le_of_not_gt h)]
      have hs : x[j]? = none := List.getElem?_eq_none (Nat.le_of_not_gt h)
      simp [Tape.init,hs]

theorem splitRewindLiteral_run (x : List Bool) :
    ∃ (c : Cfg 4 splitRewindLiteralTM.Q) (t : Nat), t ≤ 3*(pair x x).length+18 ∧
      splitRewindLiteralTM.reachesIn t (splitRewindLiteralTM.initCfg (pair x x)) c ∧
      splitRewindLiteralTM.halted c ∧
      c.input = splitStartedTape (pair x x) ∧ c.work 0 = splitStartedTape [] ∧
      c.work 1 = splitStartedTape [] ∧ c.work 2 = splitStartedTape x ∧
      (c.work 3).cells = (Tape.init (x.map Γ.ofBool)).cells ∧
      (c.work 3).head = x.length+1 ∧ c.output = splitStartedTape [] := by
  let S := pairSplitCoreTM (2 : Fin 4) 3
  let R := parkRewindTM ([2] : List (Fin 4))
  let B := (pair x x).length+1
  obtain ⟨f,hr,hh,hi,hIc,h₂,h₂0,h₂data,h₂tail,h₃,h₃0,h₃data,h₃tail,hframe,ho⟩ :=
    pairSplitCoreTM_reachesIn_initCfg (2 : Fin 4) 3 (by decide) x x
  have h₂cells := inputBits_cells_of_prefix h₂0 h₂data h₂tail
  have h₃cells := inputBits_cells_of_prefix h₃0 h₃data h₃tail
  have h0 : f.work 0 = splitStartedTape [] := hframe 0 (by decide) (by decide)
  have h1 : f.work 1 = splitStartedTape [] := hframe 1 (by decide) (by decide)
  have hIst : Tape.StartInvariant f.input := by
    unfold Tape.StartInvariant
    rw [hIc]
    exact Tape.StartInvariant.init_ofBool _
  have hWst (i : Fin 4) : Tape.StartInvariant (f.work i) := by
    fin_cases i
    · change Tape.StartInvariant (f.work 0)
      rw [h0]
      exact Tape.StartInvariant.init_ofBool []
    · change Tape.StartInvariant (f.work 1)
      rw [h1]
      exact Tape.StartInvariant.init_ofBool []
    · change Tape.StartInvariant (f.work 2)
      unfold Tape.StartInvariant
      rw [h₂cells]
      exact Tape.StartInvariant.init_ofBool x
    · change Tape.StartInvariant (f.work 3)
      unfold Tape.StartInvariant
      rw [h₃cells]
      exact Tape.StartInvariant.init_ofBool x
  have hOst : Tape.StartInvariant f.output := by
    rw [ho]; exact Tape.StartInvariant.init_ofBool []
  have hlen : x.length ≤ (pair x x).length := by simp [pair_length]
  have hs := parkRewindTM_hoareTime ([2] : List (Fin 4)) (by simp) B (by dsimp [B]; omega)
    f.input f.work f.output hIst hWst hOst (by dsimp [B]; omega) (by
      intro j hj
      have hj' : j = 2 := by simpa using hj
      subst j
      dsimp [B]
      omega)
  obtain ⟨q,t,ht,hq,hqh,hqi,hqw,hqo⟩ := hs f.input f.work f.output ⟨rfl,rfl,rfl⟩
  have hid : transitionInput f.input = f.input :=
    transitionInput_eq_self (hIst.2 _ (by omega))
  have hwd : (fun i => transitionTape (f.work i)) = f.work := by
    funext i
    apply transitionTape_eq_self
    apply (hWst i).2
    fin_cases i
    · change 1 ≤ (f.work 0).head
      rw [h0]
      decide
    · change 1 ≤ (f.work 1).head
      rw [h1]
      decide
    · change 1 ≤ (f.work 2).head
      omega
    · change 1 ≤ (f.work 3).head
      omega
  have hod : transitionTape f.output = f.output := by
    apply transitionTape_eq_self
    apply hOst.2
    rw [ho]; decide
  have hrq : R.reachesIn t
      ⟨R.qstart,transitionInput f.input,fun i => transitionTape (f.work i),transitionTape f.output⟩ q := by
    simpa only [hid,hwd,hod] using hq
  have htotal := seqTM_reachesIn_of_reachesIn S R hr hh hrq
  refine ⟨phase2Wrap S R q,pairSplitCoreTime x.length x.length+1+t,?_,htotal,
    congrArg Sum.inr hqh,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pairSplitCoreTime_eq_pair_length]
    simp only [List.length_singleton,Nat.one_mul] at ht
    rw [max_eq_right (show B+2 ≤ B+3+1 by omega)] at ht
    dsimp [B] at ht
    omega
  · change q.input = _
    rw [hqi,hIc]
    rfl
  · change q.work 0 = _
    rw [hqw]
    simp only [List.mem_singleton,show (0 : Fin 4) ≠ 2 by decide,if_false,h0]
    exact parkTape_eq_self (by decide)
  · change q.work 1 = _
    rw [hqw]
    simp only [List.mem_singleton,show (1 : Fin 4) ≠ 2 by decide,if_false,h1]
    exact parkTape_eq_self (by decide)
  · change q.work 2 = _
    rw [hqw]
    simp [h₂cells,splitStartedTape]
    rfl
  · have he : q.work 3 = f.work 3 := by
      rw [hqw]
      simp only [List.mem_singleton,show (3 : Fin 4) ≠ 2 by decide,if_false]
      exact parkTape_eq_self (by omega)
    exact congrArg Tape.cells he |>.trans h₃cells
  · have he : q.work 3 = f.work 3 := by
      rw [hqw]
      simp only [List.mem_singleton,show (3 : Fin 4) ≠ 2 by decide,if_false]
      exact parkTape_eq_self (by omega)
    change (q.work 3).head = _
    rw [he]
    omega
  · change q.output = _
    rw [hqo,ho]
    exact parkTape_eq_self (by decide)

#print axioms splitRewindLiteral_run

end PNPBlueprint.FixedAlternation.NativeSafety
