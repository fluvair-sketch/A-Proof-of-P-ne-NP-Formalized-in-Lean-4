import Complexitylib.SAT.ThreeSAT.Headline
import Complexitylib.Classes.P.Verdict
import PNP.FiniteExclusion

/-!
# Polynomial-time witness selection for exact 3SAT

One fixed FP function must return a valid witness on every solvable input. Checking
its output gives a decision procedure if it meets this specification. The converse
would require a search construction; it is not assumed here.
-/

namespace PNP.SATSelection

open Complexity
open Complexity.SAT.ThreeSAT (Witness language mem_language_iff_witness pairLang_witness_mem_P)

/-- On inputs with no witness the total function may return any string. -/
def HasSelector : Prop :=
  ∃ f ∈ FP, ∀ x, (∃ w, Witness x w) → Witness x (f x)

/-- The inputs on which this particular function returns an accepted witness. -/
def successDomain (f : List Bool → List Bool) : Set (List Bool) :=
  {x | Witness x (f x)}

theorem successDomain_eq_preimage (f : List Bool → List Bool) :
    successDomain f = (fun x => pair x (f x)) ⁻¹' pairLang Witness :=
  Set.ext fun x => (mem_pairLang_pair Witness x (f x)).symm

/-- Pair the input with its computed output, then run the paired verifier. -/
theorem successDomain_mem_P {f : List Bool → List Bool} (hf : f ∈ FP) :
    successDomain f ∈ P := by
  rw [successDomain_eq_preimage]
  exact mem_P_preimage (mem_FP_pair id_mem_FP hf) pairLang_witness_mem_P

theorem successDomain_subset (f : List Bool → List Bool) : successDomain f ⊆ language := by
  intro x hx
  exact (mem_language_iff_witness x).mpr ⟨f x, hx⟩

theorem hasSelector_iff_successDomain_eq :
    HasSelector ↔ ∃ f ∈ FP, successDomain f = language := by
  constructor
  · rintro ⟨f, hf, hs⟩
    refine ⟨f, hf, Set.Subset.antisymm (successDomain_subset f) ?_⟩
    intro x hx
    exact hs x ((mem_language_iff_witness x).mp hx)
  · rintro ⟨f, hf, heq⟩
    refine ⟨f, hf, ?_⟩
    intro x hx
    change x ∈ successDomain f
    rw [heq]
    exact (mem_language_iff_witness x).mpr hx

/-- A uniform selector suffices to decide exact 3SAT. -/
theorem decision_of_selector (hs : HasSelector) :
    Complexity.SAT.ThreeSAT.language ∈ Complexity.P := by
  obtain ⟨f, hf, heq⟩ := hasSelector_iff_successDomain_eq.mp hs
  rw [← heq]
  exact successDomain_mem_P hf

/-! ## Checked branching for FP functions -/

/-- Programs are identified by their total input-output functions. -/
abbrev Program := {f : List Bool → List Bool // f ∈ FP}

def run (a : Program) : List Bool → List Bool := a.val

private theorem exists_verifier :
    ∃ v : List Bool → Bool, (fun z => [v z]) ∈ FP ∧
      ∀ x w, v (pair x w) = true ↔ Witness x w := by
  obtain ⟨v, hv, h⟩ := mem_P_iff_exists_decisionFn.mp pairLang_witness_mem_P
  exact ⟨v, hv, fun x w => (h (pair x w)).symm.trans (mem_pairLang_pair Witness x w)⟩

/-- Fix the same verifier for all programs, before any input is given. -/
noncomputable def test (a : Program) (x : List Bool) : Bool :=
  exists_verifier.choose (pair x (run a x))

theorem test_mem_FP (a : Program) : (fun x => [test a x]) ∈ FP :=
  mem_FP_comp (mem_FP_pair id_mem_FP a.property) exists_verifier.choose_spec.1

/-- A test is indexed by the program whose output it checks. Branching uses only
that test, not a decider for the set of solvable inputs. -/
noncomputable def checkedBranching : FiniteExclusion.CheckedBranching Witness run test where
  fallback := ⟨id, id_mem_FP⟩
  check := id
  check_spec a x := exists_verifier.choose_spec.2 x (run a x)
  branch b a d :=
    ⟨fun x => if test b x = true then run a x else run d x,
      (FPPred.of_flag (test_mem_FP b)).ite_mem_FP a.property d.property⟩
  branch_spec := fun _ _ _ _ => rfl

theorem hasSelector_iff_solves :
    HasSelector ↔ ∃ a : Program, FiniteExclusion.Solves Witness (run a) := by
  constructor
  · rintro ⟨f, hf, hs⟩
    exact ⟨⟨f, hf⟩, hs⟩
  · rintro ⟨a, ha⟩
    exact ⟨a.val, a.property, ha⟩

/-- A single finite family must cover all solvable inputs. Its winning member may
vary with the input, since the first successful output can be found by checking. -/
theorem hasSelector_iff_finite_cover :
    HasSelector ↔ ∃ F : Finset Program, language ⊆ ⋃ a ∈ F, successDomain (run a) := by
  rw [hasSelector_iff_solves]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨{a}, ?_⟩
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_singleton_self a,
      ha x ((mem_language_iff_witness x).mp hx)⟩
  · rintro ⟨F, hF⟩
    refine ⟨checkedBranching.merge F.toList, checkedBranching.solves_of_finite_cover F ?_⟩
    intro x hx
    obtain ⟨a, ha, hs⟩ := Set.mem_iUnion₂.mp (hF ((mem_language_iff_witness x).mpr hx))
    exact ⟨a, ha, hs⟩

/-- Allowing the program itself to depend on the input always suffices. -/
theorem pointwise_cover (x : List Bool) (hx : x ∈ language) :
    ∃ a : Program, x ∈ successDomain (run a) := by
  obtain ⟨w, hw⟩ := (mem_language_iff_witness x).mp hx
  exact ⟨⟨fun _ => w, constFn_mem_FP w⟩, hw⟩

theorem not_hasSelector_iff_finiteFailure :
    ¬ HasSelector ↔ FiniteExclusion.FiniteFailure Witness run := by
  rw [hasSelector_iff_solves]
  exact FiniteExclusion.no_solver_iff_finiteFailure checkedBranching

/-- The common excluding ultrafilter cannot be concentrated at any one input. -/
theorem not_hasSelector_iff_exists_ultrafilter :
    ¬ HasSelector ↔ ∃ ξ, FiniteExclusion.IsExcluding Witness run ξ ∧ ∀ x, ξ ≠ pure x := by
  rw [not_hasSelector_iff_finiteFailure, FiniteExclusion.finiteFailure_iff_exists_ultrafilter]
  constructor
  · rintro ⟨ξ, hξ⟩
    refine ⟨ξ, hξ, hξ.ne_pure ?_⟩
    intro x hx
    exact pointwise_cover x ((mem_language_iff_witness x).mpr hx)
  · rintro ⟨ξ, hξ, _⟩
    exact ⟨ξ, hξ⟩

end PNP.SATSelection
