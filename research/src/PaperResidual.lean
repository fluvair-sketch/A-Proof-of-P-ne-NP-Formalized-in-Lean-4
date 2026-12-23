import PaperSeparator

/-! Dropping the requirement of a unique code per behaviour. A
fast encoder that never merges opposite answers must, conditional on
separation, use infinitely many different codes within EACH of two
fixed behaviours. This is an equivalence, not an assumption. -/
namespace Elevator.Paper.Residual
open Complexity Complexity.SAT BarrierRoundTrip
open _root_.Elevator.Paper.Spectrum (fold A B)
open scoped Classical
noncomputable section

def correct (C : W → W) := ∀ x y, C (Screen.printed true x)=C (Screen.printed true y) →
  (Screen.printed true x∈Circuit.closed ↔ Screen.printed true y∈Circuit.closed)

def outcome (b : Bool) (x : W) := (Screen.printed true x∈Circuit.closed ↔ b=true)
def outputs (C : W → W) (b : Bool) : Set W :=
  {y | ∃ x, outcome b x ∧ C (Screen.printed true x)=y}

theorem membership {C : W → W} (h : correct C) (b : Bool) (x : W) :
    C (Screen.printed true x)∈outputs C b ↔ outcome b x := by
  constructor
  · rintro ⟨y,t,e⟩;exact (h _ _ e).symm.trans t
  · exact fun t => ⟨x,t,rfl⟩

theorem finite {C : W → W} (fp : C∈FP) (safe : correct C) (b : Bool)
    (small : (outputs C b).Finite) : P=NP := by
  have test := Outside.test small.toFinset
  have mark : FPPred (fun z => z∈outputs C b) :=
    test.of_iff (fun _ => small.mem_toFinset)
  have hit (x : W) : C (Screen.printed true x)∈outputs C b ↔ outcome b x := membership safe b x
  have same (x : W) : Screen.printed true x∉Circuit.closed ↔ x∈SAT.language :=
    (Screen.observation x).2.2.2.2
  have check := mark.comp (mem_FP_comp (Screen.uniform true) fp)
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  cases b
  · apply check.of_iff
    intro x
    change C (Screen.printed true x)∈outputs C false ↔ _
    exact (hit x).trans (by simpa [outcome] using same x)
  · apply check.not.of_iff
    intro x
    change (¬C (Screen.printed true x)∈outputs C true) ↔ _
    exact (not_congr (hit x)).trans (by simpa [outcome] using same x)

def spreading := ∀ C∈FP, correct C → ∀ b, (outputs C b).Infinite

theorem spread_iff : spreading ↔ P≠NP := by
  constructor
  · intro law eq
    have ok : correct fold := fun _ _ h =>
      Spectrum.decision ((Spectrum.canonical _ _).mp h)
    have all (b : Bool) : outputs fold b ⊆ ({fold A,fold B} : Set W) := by
      rintro _ ⟨x,_,rfl⟩
      obtain ⟨p,q⟩ := Spectrum.two Spectrum.canonical true (Screen.base x)
      by_cases h : Screen.printed true x∈Circuit.closed
      · exact Or.inl (p.mpr h)
      · exact Or.inr (q.mpr h)
    exact (law fold (Spectrum.complete_cost.mpr eq) ok true)
      (((Set.finite_singleton (fold B)).insert (fold A)).subset (all true))
  · exact fun ne _ fp ok b h => ne (finite fp ok b h)

theorem replay : PNP.ArithmeticTransfer.SourceTransfer ↔ spreading :=
  Positive.Lap.r1_strength.trans spread_iff.symm

end
end Elevator.Paper.Residual
#print axioms Elevator.Paper.Residual.finite
#print axioms Elevator.Paper.Residual.replay
