import ThreeBarriers
import LevelTwo
import PinnedStack
import PinnedContrast
import PublicCells

/-! Main statements in one dependency closure. The same odd kernel at
the explicit and oracle inputs. All standard complexity classes are the
workspace's ordinary machine classes. No admission layer is imported. -/
namespace BarrierRoundTrip.Exit
open Complexity OracleDiagonal
open scoped Classical
noncomputable section

/-- The honest two-block formula is realizable even with the genuine
observation geometry, a known successful alternative panel and fixed
diagonal witnesses. Releasing the designated panel on that very same
reduction gives the constant-yes language. -/
theorem actual_stack (T : Language) :
    ThreeBarriers.PublicForm T ↔ Pinned.format T := by
  rw [ThreeBarriers.explicit_level,Pinned.sigma]

theorem stack_return (T : Language) (h : ThreeBarriers.PublicForm T) :
    ∃ p, ∃ f ∈ FP, (∀ y, Pinned.promise (Pinned.input (f y))) ∧
      Pinned.enter p f Pinned.fixed = T ∧
      Pinned.enter p f (Board.language 2) = Set.univ :=
  Pinned.comparison T ((ThreeBarriers.explicit_level T).mp h)

/-- Two unrelated subscripts. The first '2' is the observation level.
The second one in SigmaP 2 is the number of quantifier blocks. -/
theorem classification :
    NPComplete (Board.language 2) ∧ coNPComplete Pinned.fixed ∧
    (∀ k, (Board.language k = ∅ ∨ NPComplete (Board.language k))) ∧
    ((∀ T ∈ SigmaP 2, T ≤ₚ Board.language 2) ↔ NP = coNP) ∧
    (∀ k, Board.language k ∈ P ↔ P = NP) := by
  refine ⟨LevelTwo.complete,Pinned.fixed_complete,AllLevels.classification,?_,Coverage.decision_iff⟩
  exact LevelTwo.second_hard_iff.trans CoLevel.sigma_two_iff

theorem exchange :
    (∀ k, ∃ h d, KernelReturn.Reads k h d) ∧
    ((∃ h d, ∀ k, KernelReturn.Reads k h d) ↔ P = NP) ∧
    ((∀ k, k < KernelReturn.height k) ↔ P ≠ NP) ∧
    ((∀ k, NPComplete (Board.language k)) ↔ P ≠ NP) :=
  ⟨KernelReturn.each,KernelReturn.uniform_iff,KernelReturn.strict_iff,AllLevels.unbounded⟩

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]

/-- This is the same A for ordinary Boolean and low-degree queries, any
fixed ordinary base U, and any choice of an explicit pinned-stack language.
Every Boolean slice has eight marked addresses (length ≥ 7), every
target slice is constant. See Guarded.eight and Guarded.all_values. -/
theorem same_oracle (i : ι) (U : BooleanOracle) (tag : ι ↪ Guarded.W) :
    ∃ A : Oracle K,
      let L := Relative.target A
      let B := Guarded.base i A
      let rich := Guarded.rich i U (Guarded.codec K tag) A
      Guarded.Joint i U (fun _ => Guarded.codec K tag) A ∧
      (∀ b, Guarded.cellWord B b ∉ P) ∧
      (¬ Pinned.format L) ∧ (¬ ThreeBarriers.PublicForm L) ∧
      (∀ k, ¬ L ≤ₚ Board.language k) ∧
      ∀ H, Pinned.format H → ¬Relative.fast (ExtraOracle.plus rich H) L := by
  obtain ⟨A,diag⟩ := Guarded.joint i U (fun _ => Guarded.codec K tag)
  have fail := diag.2.2.1
  have out := fail.2.1
  refine ⟨A,diag,Guarded.neither i A out,?_,?_,?_,?_⟩
  · exact fun h => out (SigmaP_subset_PH 2 ((Pinned.sigma _).mp h))
  · exact fun h => out (SigmaP_subset_PH 2 ((ThreeBarriers.explicit_level _).mp h))
  · rintro k ⟨f,hf,red⟩
    have eq : Relative.target A = f ⁻¹' Board.language k := Set.ext red
    apply out
    apply SigmaP_subset_PH 1
    rw [sigma_one,eq]
    exact mem_NP_preimage hf (AllLevels.mem_np k)
  · exact fun H h => (fail.2.2 0).2 H (SigmaP_subset_PH 2 ((Pinned.sigma H).mp h))

/-- A specific attempted transfer. One can choose any ordinary pinned
stack as extra help, but access to B remains through the indicated ports.
This implication does not follow from the ordinary collapse theorem here. -/
def exportPinned (K : ι → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (i : ι) (U : BooleanOracle) (tag : ι ↪ Guarded.W) :=
  ∀ A : Oracle K, ∃ H, Pinned.format H ∧
    Relative.fast (ExtraOracle.plus (Guarded.rich i U (Guarded.codec K tag) A) H)
      (Relative.target A)

theorem denied (i : ι) (U : BooleanOracle) (tag : ι ↪ Guarded.W) :
    ¬ exportPinned K i U tag := by
  obtain ⟨A,_,_,_,_,_,no⟩ := same_oracle (K:=K) i U tag
  intro give
  obtain ⟨H,form,works⟩ := give A
  exact no H form works

theorem proposed (i : ι) (U : BooleanOracle) (tag : ι ↪ Guarded.W) :
    ((P = NP) → exportPinned K i U tag) ↔ P ≠ NP :=
  ⟨fun bridge e => denied i U tag (bridge e),fun ne e => (ne e).elim⟩

end
end BarrierRoundTrip.Exit

#print axioms BarrierRoundTrip.Exit.actual_stack
#print axioms BarrierRoundTrip.Exit.stack_return
#print axioms BarrierRoundTrip.Exit.classification
#print axioms BarrierRoundTrip.Exit.exchange
#print axioms BarrierRoundTrip.Exit.same_oracle
#print axioms BarrierRoundTrip.Exit.denied
#print axioms BarrierRoundTrip.Exit.proposed
