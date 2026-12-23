import UnjoinedGame
import MatchingWorld
import MatchingCanonical

/-! Typed conclusions of the cut. The former two-way gluing has been
removed, and even the truth problem used on the open side can be
granted as an auxiliary oracle. The ordinary P vs NP assertion is not
a premise of any unconditional result in this file. -/
namespace BarrierRoundTrip.Conclusion
open Complexity
open scoped Classical
noncomputable section

theorem unglued :
    Static.Complete Stars.isolated ∧ Static.Complete Static.scalar ∧
    Static.Complete Static.named ∧ NPComplete Static.released ∧
    NPComplete Stars.incident ∧ coNPComplete Stars.emptyAt :=
  ⟨Stars.complete,Static.both_complete.1,Static.both_complete.2,
    Release.complete,Stars.one_address⟩

theorem strength :
    (Stars.FindHole ↔ P = NP) ∧ (Stars.FillAll ↔ P = NP) ∧
    (Static.RoundTrip ↔ P = NP) ∧
    (Stars.isolated ≤ₚ Static.released ↔ NP = coNP) ∧
    (Stars.isolated ∈ P ↔ P = NP) ∧
    ((∀ k, (Board.language k).Nonempty) ↔ P ≠ NP) :=
  ⟨Stars.find_iff,Stars.fill_iff,Static.roundtrip_iff,Release.recompile Stars.complete,
    Static.decision_iff Stars.complete,Board.survival⟩

/-- The closed promise and the open forest agree instance by instance,
and the free panel is still present on every reduced word. -/
theorem cut_preserves (T : Language) (source : T ∈ SigmaP 2) :
    ∃ g ∈ FP, ∀ x, (x ∈ T ↔ g x ∈ Stars.isolated) ∧
      (x ∈ T ↔ g x ∈ Static.scalar) ∧ (x ∈ T ↔ g x ∈ Static.named) ∧
      g x ∈ Static.released := by
  obtain ⟨g,fp,h⟩ := Cut.same_instance T source
  exact ⟨g,fp,fun x => ⟨(h x).1,(h x).2.1,(h x).2.2.1,(h x).2.2.2.1⟩⟩

variable {ι : Type} {K : ι → Type} [∀ i, Fintype (K i)] [∀ i, Field (K i)]

/-- The Boolean matching edge test restricted to triples (w,w,w). -/
def diagonal (A : Joint.Data K) : Language :=
  {w | Matching.edge (A w.length).bit (A w.length).key w.get (w.get,w.get)}

theorem one_cell (i : ι) (A : Joint.Data K) :
    diagonal A = Guarded.cellWord (Guarded.base i (Joint.panels A)) false := by
  ext w
  change Matching.edge (A w.length).bit (A w.length).key w.get (w.get,w.get) ↔
    Wiring.read i (Guarded.blank K) (Joint.panels A) (Wiring.head false ++ w) = true
  rw [Wiring.slot_iff]
  have key : w = Wiring.key (Joint.panels A) w.length ↔ w.get = (A w.length).key := by
    rw [← List.ofFn_injective.eq_iff, List.ofFn_get]
    rfl
  change _ ↔ (A w.length).bit = false ∧ w = Wiring.key (Joint.panels A) w.length
  rw [key]
  simp only [Matching.edge,Matching.active,ne_eq,eq_self,true_and]
  exact ⟨fun ⟨e,alt⟩ => ⟨alt.resolve_left (not_not.mpr e),e⟩,fun ⟨f,e⟩ => ⟨e,Or.inr f⟩⟩

/-- Giving the matching and K15 polynomial evaluations to the decider
on the SAME instance does not restore public uniformity. Even a call
to the unglued complete language is permitted in the last conjunct. -/
theorem counterexample (i : ι) (U : BooleanOracle) (tag : ι ↪ Joint.W) :
    ∃ A : Joint.Data K,
      let L := Joint.goal A
      let O := Matching.full i U tag A
      Matching.outside i U tag A ∧
      diagonal A ∉ P ∧
      (¬ L ≤ₚ Stars.isolated) ∧
      (¬ L ≤ₚ Static.scalar) ∧
      (¬ L ≤ₚ Static.named) ∧
      ¬Relative.fast (ExtraOracle.plus O Stars.isolated) L := by
  obtain ⟨A,h⟩ := Matching.coexist (K:=K) i U tag
  obtain ⟨_,_,_,_,_,_,_,_,_,dark,_,no⟩ := (show Matching.outside i U tag A from h)
  refine ⟨A,h,?_,(no _ Stars.complete).1,(no _ Static.both_complete.1).1,
    (no _ Static.both_complete.2).1,(no _ Stars.complete).2⟩
  rw [one_cell i]
  exact dark false

theorem export_iff (i : ι) (U : BooleanOracle) (tag : ι ↪ Joint.W) :
    ((Stars.FindHole → Matching.Export K i U tag) ↔ P ≠ NP) ∧
    ((Stars.FillAll → Matching.Export K i U tag) ↔ P ≠ NP) ∧
    ((Static.RoundTrip → Matching.Export K i U tag) ↔ P ≠ NP) := by
  rw [Stars.separate.1,Stars.separate.2.1]
  have e := Matching.strength (K:=K) i U tag
  exact ⟨e,e,e⟩

end
end BarrierRoundTrip.Conclusion

#print axioms BarrierRoundTrip.Conclusion.unglued
#print axioms BarrierRoundTrip.Conclusion.strength
#print axioms BarrierRoundTrip.Conclusion.cut_preserves
#print axioms BarrierRoundTrip.Conclusion.one_cell
#print axioms BarrierRoundTrip.Conclusion.counterexample
#print axioms BarrierRoundTrip.Conclusion.export_iff
