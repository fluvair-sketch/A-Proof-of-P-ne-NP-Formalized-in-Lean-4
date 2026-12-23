import FourthCopy

/-! Exact asymmetry under a public replacement of a single final literal. Both output words, including the entire shared prefix, are ordinary FP functions. The two distinct programs can be named prior to seeing an input. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Tail
open Scope (Request satisfied)
variable {r : Request}

def easy (s : Bool) := ∃ J∈FP, sync s J
def detect (s : Bool) :=
  ∃ B∈P, ∀ x, middle x∈B ↔ output s (middle x)∈ThreeSAT.language
theorem value (s : Bool) : easy s ↔ s=false ∨ P=NP := by
  cases s
  · exact iff_of_true left_cost (.inl rfl)
  exact right_cost.trans (by simp)
theorem optimal (s : Bool) : detect s ↔ easy s := by
  constructor
  · rintro ⟨B,p,h⟩
    cases s
    · exact left_cost
    apply right_cost.mpr
    have r : SAT.language ≤ₚ B := ⟨_,first_fp,fun x => (right x).symm.trans (h x).symm⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P p)
  rintro ⟨J,p,h⟩
  refine ⟨J ⁻¹' Elevator.Middle.language,mem_P_preimage p Elevator.Middle.in_P,fun x => ?_⟩
  rw [Set.mem_preimage,h x];exact Scope.Arity.meaning _
theorem two : (∃ J∈FP, sync false J) ∧
    ((∃ J∈FP, sync true J) ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬detect true) :=
  ⟨left_cost,right_cost,by rw [BarrierRoundTrip.Positive.Lap.r1_strength,optimal,easy,right_cost]⟩

theorem separation (x : W) :
    let z := middle x
    output false z=common z++[false,false,false,true,true,false] ∧
    output true z=common z++[true,true,false,true,true,false] ∧
    output false z∈ThreeSAT.language ∧
    (output true z∈ThreeSAT.language ↔ x∈SAT.language) ∧
    (output true z∉ThreeSAT.language ↔ oddSlot z) ∧
    (∀ d : ℤ, d≠0 → (output true z∉ThreeSAT.language ↔ extensionAt z true d)) ∧
    (windingAt z false={0}) ∧
    (windingAt z true=(if x∈SAT.language then {0} else Set.univ)) := by
  have g : output true (middle x)∉ThreeSAT.language ↔ oddSlot (middle x) :=
    (not_congr (right x)).trans (pin_slot x).symm
  exact ⟨same_prefix _ _,same_prefix _ _,left x,right x,g,fun _ d => g.trans (nonzero x d).2.symm,
    exact_pair x⟩

end Tail

end
end KnotRoundTrip.Next.Fourth
