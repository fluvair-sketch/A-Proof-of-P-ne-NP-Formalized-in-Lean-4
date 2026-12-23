import PairedCanonical

/-! Final cut and simultaneous test. Both explicit and external
families have holes and nonholes on every promised input. The first
bit of the hole is the target, not the existence of a solution.
The missing implication from ordinary computation remains explicit. -/
namespace BarrierRoundTrip.CutConclusion
open Complexity Joint
open scoped Classical
noncomputable section

theorem public_side :
    (∀ T, Shores.Expresses T ↔ T ∈ SigmaP 2 ∩ PiP 2) ∧
    (Shores.Direction ↔ P = NP) ∧
    (Shores.Pick ↔ P = NP) ∧
    (Shores.ZeroWitness ↔ P = NP) ∧
    (Shores.Checks ↔ P = NP) ∧
    ¬∃ y, Shores.domain y ∧ ∀ b, ¬Shores.correct y b :=
  ⟨Shores.characterization,Shores.direction_iff,Shores.pick_iff,
    Shores.zero_iff,Shores.check_iff,Shores.no_common_miss⟩

variable {ι : Type} {K : ι → Type} [∀ i, Fintype (K i)] [∀ i, Field (K i)]

omit [∀ i, Fintype (K i)] in
def diag (A : Data K) : Language := {w |
  Paired.edge (A w.length).bit (A w.length).key (true,w.get) (true,w.get,w.get)}

theorem diag_eq (i : ι) (A : Data K) :
    diag A = Guarded.cellWord (Guarded.base i (panels A)) false := by
  rw [← Conclusion.one_cell]
  ext w
  simp only [diag,Conclusion.diagonal,Set.mem_ofPred_eq,Paired.diagonal]
  cases (A w.length).bit <;> simp [Matching.edge,Matching.active]

/-- Even a single fixed diagonal of the combined matching cannot be
supplied by an ordinary P test on this external example. The promise
never runs out of either side. -/
theorem exterior (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :
    ∃ A : Data K,
      let L := Paired.target A
      let R := Paired.full i U tag A
      Paired.Outside i U tag A ∧
      (∀ x : W, let s := A x.length
                (∀ l, Paired.emptyAt s.bit s.key l ↔ l=(s.bit,s.key)) ∧
                (x ∈ L ↔ s.bit=true)) ∧
      diag A ∉ P ∧
      (¬Shores.Expresses L) ∧
      ¬Relative.fast (ExtraOracle.plus R (Shores.onSide true)) L := by
  obtain ⟨A,h⟩ := Paired.coexist (K:=K) i U tag
  obtain ⟨_,_,_,_,_,_,_,out,missing,_,all⟩ := (show Paired.Outside i U tag A from h)
  refine ⟨A,h,fun x => ⟨Paired.isolated _ _,Paired.first_bit _ _⟩,?_,missing,
    all _ (SigmaP_subset_PH 2 (Shores.side_upper true))⟩
  rw [diag_eq i]
  rw [Paired.same_target] at out
  exact Guarded.neither i (panels A) out false

theorem proposed_exit (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :
    (¬Paired.Transfer K i U tag) ∧
    ((Shores.Direction → Paired.Transfer K i U tag) ↔ P ≠ NP) ∧
    ((Static.RoundTrip → Paired.Transfer K i U tag) ↔ P ≠ NP) := by
  refine ⟨Paired.no_transfer i U tag,Paired.exit_iff i U tag,?_⟩
  rw [Static.roundtrip_iff.trans Shores.direction_iff.symm]
  exact Paired.exit_iff i U tag

end
end BarrierRoundTrip.CutConclusion

#print axioms BarrierRoundTrip.CutConclusion.public_side
#print axioms BarrierRoundTrip.CutConclusion.exterior
#print axioms BarrierRoundTrip.CutConclusion.proposed_exit
