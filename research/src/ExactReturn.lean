import CausalPair
import ReturnArrow

/-! # An explicit injection, exact inverse, and mutual return without a self-read -/
namespace ExactReturn
open GateSelf OrthCore ProgramGraph EightPair CausalPair FiberReturn

/-- The public selector just switches sides, using the two actual ordered
programs. Both directions are instances of one deterministic rule. -/
def vertex (i : Bool) := if i then B else A
def rule (i : Bool) := !i

theorem inverse : IsSection rule rule := by intro i; cases i <;> rfl

theorem legal (i : Bool) : Ordered (vertex i) := by
  cases i with
  | false => exact actual.1
  | true => exact actual.2

theorem partners (i : Bool) : Mutual (label (vertex i)) (label (vertex (rule i))) := by
  cases i with
  | false => exact pair
  | true => exact ⟨pair.2,pair.1⟩

theorem exact_return :
    Function.Injective rule ∧ (∀ i, rule (rule i) = i) ∧
    ∀ i, Ordered (vertex i) ∧ Mutual (label (vertex i)) (label (vertex (rule i))) ∧
      Linked label (vertex i) (vertex (rule i)) ∧
      Walk label 2 (vertex i) (vertex i) ∧
      (label (vertex (rule i))).out = (label (vertex i)).target ∧
      (label (vertex i)).out ≠ (label (vertex i)).target ∧
      ¬ Free (vertex i) (label (vertex (rule i))).out := by
  have h := ReturnArrow.return_map vertex vertex rule rule inverse partners
  refine ⟨h.1,inverse,fun i => ?_⟩
  have two := (h.2.2 i).1
  rw [inverse i] at two
  exact ⟨legal i,partners i,Relation.EqvGen.rel _ _ (partners i),two,
    (partners i).1,no_loop _,(h.2.2 i).2.2.2⟩

/-- In particular the suggested identification is false even on a whole
mutual component with both orientations and no non-causal slot. -/
theorem not_identified :
    ¬ (∀ S π : Bool → Bool, IsSection π S →
      (∀ i, Mutual (label (vertex i)) (label (vertex (S i)))) →
      ∃ i, Free (vertex i) (label (vertex (S i))).out) := by
  intro h
  obtain ⟨i,old⟩ := h rule rule inverse partners
  exact new_read (partners i).1 old

/-- At one concrete address the two outputs are 1 and 0 respectively. -/
theorem displayed : ∃ u : Addr 8,
    (label A).out u = 1 ∧ (label A).target u = 0 ∧
    (label B).out u = 0 ∧ (label B).target u = 1 := by
  refine ⟨(![0,0],![1,0],![0,0,0,0,1,0,0,0]),?_⟩
  rw [out_A,target_A,out_B,target_B]
  decide +kernel
end ExactReturn
