import OwnPredict

/-! Count exceptions to the finite predictor along the genuine
physical simulator. The choice bit is fixed to false throughout.
All indices are relative to the first frame of this interval. -/
namespace CoastlineQ.Own.Macro
open Complexity Complexity.TM Complexity.NTM.SingleTape
open scoped Classical
noncomputable section
variable {k : ℕ} (N : NTM k)
abbrev Physical := Cfg 1 (SimQ k N.Q)

def atStep (z : Physical N) (i : ℕ) : Physical N :=
  (NTM.singleTapeSim N).trace i (fun _ => false) z

def faults (z : Physical N) (T : ℕ) :=
  ((Finset.range T).filter fun i => ¬Motion.calm (Predict.predictor N) (atStep N z i)).card

variable {N} {z : Physical N} {T B : ℕ}

theorem count (S : Finset ℕ) (cost : S.card≤B)
    (outside : ∀ i<T, i∉S → Motion.calm (Predict.predictor N) (atStep N z i)) :
    faults N z T≤B := by
  apply le_trans _ cost
  apply Finset.card_le_card
  intro i m
  obtain ⟨p,q⟩ := Finset.mem_filter.mp m
  exact Classical.byContradiction (fun h => q (outside i (Finset.mem_range.mp p) h))

theorem bound : faults N z T≤T :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

end
end CoastlineQ.Own.Macro
#print axioms CoastlineQ.Own.Macro.count
