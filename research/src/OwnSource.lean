import OwnTime
import LapClosure

/-! Integration with the original target, without importing its
open module. The antecedent stays explicit. The field called cut
requires a rejection at every time but may choose a different
component after seeing that time. -/
namespace CoastlineQ.Own.Source
open Complexity Complexity.TM Complexity.CircuitCode
open PNP.ArithmeticTransfer
open PNP.Weaving (Supply)
open BarrierRoundTrip.Positive.Lap (r1_strength)
open scoped Classical
noncomputable section

def cover (j : ℕ) (A : TM j) :=
  ∀ L, ∃ x : Qualified A, L≤length A x ∧
    ∃ (i : ℕ) (C : Fin i → RawCircuit),
      portfolio A x Finset.univ C ∧ Time.cut A x Finset.univ C

theorem fail {j : ℕ} {A : TM j} (norm : Reset.marked A) (h : cover j A) : False := by
  obtain ⟨N,denied⟩ := Time.forbidden A norm
  obtain ⟨x,g,i,C,u,k⟩ := h N
  exact denied x g _ _ _ u k

def construct :=
  Nonempty Supply → ∃ (j : ℕ) (A : TM j), fast A ∧ Reset.marked A ∧ cover j A

theorem supply (h : Nonempty Supply) : Complexity.P=Complexity.NP := by
  by_contra sep
  exact not_discounted (r1_strength.mpr sep h)

theorem program (h : Nonempty Supply) :
    ∃ (j : ℕ) (A : TM j), fast A ∧ Reset.marked A :=
  Reset.choose (supply h)

theorem transfer (h : construct) : SourceTransfer := by
  intro z
  obtain ⟨_,_,_,norm,c⟩ := h z
  exact (fail norm c).elim

theorem status : construct ↔ SourceTransfer := by
  refine ⟨transfer,fun h z => ?_⟩
  exact (not_discounted (h z)).elim

theorem separation (h : construct) : Complexity.P≠Complexity.NP :=
  separation_of_transfer (transfer h)

theorem strength : construct ↔ Complexity.P≠Complexity.NP := status.trans r1_strength

end
end CoastlineQ.Own.Source
#print axioms CoastlineQ.Own.Source.program
#print axioms CoastlineQ.Own.Source.transfer
#print axioms CoastlineQ.Own.Source.strength
