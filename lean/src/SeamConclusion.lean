import DirectionLower

/-! Endpoint for the cut proof chain. Which side is occupied by holes
is a decision on an explicit mixed input. Two constant answers cover the
promise, but a uniform selector of the correct one is precisely the issue. -/
namespace BarrierRoundTrip.Shores
open Complexity
open Stars (W)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def correct (y : W) (b : Bool) := ∀ a, hole y a → b = side a

theorem two_constants (y : W) (h : domain y) : ∃! b, correct y b := by
  obtain ⟨a,v,no⟩ := h.1.2.1
  refine ⟨side a,fun b hb => h.2.2 a b ⟨v,no⟩ hb,?_⟩
  exact fun b hb => hb a ⟨v,no⟩

/-- One cannot exchange the program/input quantifiers for the
two-element set of constant answers. Simultaneous failure is impossible. -/
theorem no_common_miss : ¬∃ y, domain y ∧ (∀ b : Bool, ¬correct y b) := by
  rintro ⟨y,h,miss⟩
  obtain ⟨b,ok,_⟩ := two_constants y h
  exact miss b ok

def Checks := ∃ V : W → Prop, FPPred V ∧
  ∀ y, domain y → ∀ b : Bool, (V (pair y [b]) ↔ correct y b)

theorem check_iff : Checks ↔ P = NP := by
  rw [← direction_iff]
  constructor
  · rintro ⟨V,test,works⟩
    have one := test.comp (mem_FP_pair id_mem_FP (constFn_mem_FP [true]))
    refine ⟨_,one,fun y h a hit => ?_⟩
    change V (pair y [true]) ↔ _
    rw [works y h]
    exact ⟨fun good => (good _ hit).symm,fun ok t ht => ok.symm.trans (h.2.2 _ _ hit ht)⟩
  · rintro ⟨d,fp,dec⟩
    let V := fun z => (d (pairFst z) ∧ side (pairSnd z)=true) ∨
        (¬ d (pairFst z) ∧ ¬side (pairSnd z)=true)
    have read := side_fp pairSnd_mem_FP
    have first := fp.comp pairFst_mem_FP
    have easy : FPPred V := (first.and read).or (first.not.and read.not)
    refine ⟨V,easy,fun y h b => ?_⟩
    obtain ⟨a,v,miss⟩ := h.1.2.1
    have flag := dec y h a ⟨v,miss⟩
    have eq : correct y b ↔ b=side a :=
      ⟨fun ok => ok _ ⟨v,miss⟩,fun e t ht => e.trans (h.2.2 a t ⟨v,miss⟩ ht)⟩
    simp only [V,pairFst_pair,pairSnd_pair,flag,eq,show side [b]=b from rfl]
    cases b <;> cases side a <;> decide

/-- At any fixed level, success and failure can be indistinguishable
on the compiled mixed family exactly when lack of a uniform bound
persists through ALL k. No such unboundedness is assumed in the proof. -/
theorem collision {g : W → W} (fp : g ∈ FP) (make : ∀ x, Instance x (g x)) :
    (∀ k, ∃ x z, x ∈ SAT3 ∧ z ∉ SAT3 ∧ signature k (g x) = signature k (g z)) ↔ P ≠ NP := by
  constructor
  · intro all eq
    obtain ⟨d,test,dec⟩ := direction_iff.mpr eq
    obtain ⟨k,cap⟩ := (FixedTests.test_iff _).mp (FPPred.mem_P test)
    have right (x) : d (g x) ↔ x ∈ SAT3 := by
      have h := admissible (make x)
      obtain ⟨a,v,miss⟩ := h.1.2.1
      exact (dec (g x) h a ⟨v,miss⟩).trans (bit (make x) v miss)
    obtain ⟨x,z,yes,no,same⟩ := all k
    have share : d (g x) ↔ d (g z) := decide_eq_decide.mp (cap.constant_on_types same)
    exact no ((right z).mp (share.mp ((right x).mpr yes)))
  · intro ne k
    by_contra fail
    apply ne
    let accept := fun u => ∃ x ∈ SAT3, signature k (g x) = u
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    apply ((FixedTests.read k accept).comp fp).of_iff
    intro z
    constructor
    · rintro ⟨x,h,same⟩
      exact Classical.byContradiction fun n => fail ⟨x,z,h,n,same⟩
    · exact fun h => ⟨z,h,rfl⟩

theorem endpoint :
    (∀ T, Expresses T ↔ T ∈ SigmaP 2 ∩ PiP 2) ∧
    (Direction ↔ P = NP) ∧ (Pick ↔ P = NP) ∧ (ZeroWitness ↔ P = NP) ∧
    (Checks ↔ P = NP) ∧
    (∃ g ∈ FP, (∀ x, Instance x (g x)) ∧
      ((∀ k, ∃ x z, x ∈ SAT3 ∧ z ∉ SAT3 ∧ signature k (g x) = signature k (g z)) ↔ P ≠ NP)) := by
  obtain ⟨g,fp,h⟩ := build
  exact ⟨characterization,direction_iff,pick_iff,zero_iff,check_iff,g,fp,h,collision fp h⟩

variable {ι : Type} {K : ι → Type} [∀ i, Fintype (K i)] [∀ i, Field (K i)]

theorem no_transfer (i : ι) (U : BooleanOracle) (tag : ι ↪ Joint.W) :
    (∃ A : Joint.Data K, Matching.outside i U tag A ∧ ¬Expresses (Joint.goal A)) ∧
    ((Direction → Matching.Export K i U tag) ↔ P ≠ NP) := by
  obtain ⟨A,h⟩ := Matching.coexist (K:=K) i U tag
  refine ⟨⟨A,h,fun rep => h.2.2.2.1 (SigmaP_subset_PH 2 (upper rep).1)⟩,?_⟩
  rw [direction_iff,← Static.roundtrip_iff]
  exact Matching.strength i U tag

end
end BarrierRoundTrip.Shores
#print axioms BarrierRoundTrip.Shores.no_common_miss
#print axioms BarrierRoundTrip.Shores.check_iff
#print axioms BarrierRoundTrip.Shores.collision
#print axioms BarrierRoundTrip.Shores.endpoint
#print axioms BarrierRoundTrip.Shores.no_transfer
