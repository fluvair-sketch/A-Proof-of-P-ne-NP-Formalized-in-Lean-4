import LocalExit

/-! # Matching the three proof-side conditions without intersecting
separately nonempty sets. The screening decoder must be an actual FP
program solving any instance on which its signal is present. The general
Cauchy--Walsh list decoder giving this implication is a paper argument.
-/
namespace CommonSource
open LivePairs CheckedMenu FullExterior LocalExit
open Weave.OddCube
open scoped Classical
noncomputable section

/-- Signal may be a relation between the actual prediction and any
particular valid answer. The decoder does not take this answer as input. -/
structure Screen where
  signal : Query → CheckedMenu.Word → Prop
  decoder : Program
  recover : ∀ q w, Follow.Ext q w → signal q w → good decoder q

def safe (q : Query) (b : Screen) := ∀ w, Follow.Ext q w → ¬ b.signal q w

theorem together (source : ∃ u v, opposed u v) (k : ℕ) (S : Finset Program)
    (b : Screen) (old : Finset Query) :
    ∃ q, q ∉ old ∧ yes q ∧ miss S q ∧ safe q b ∧ Sealed k Set.univ (view k q) := by
  obtain ⟨l,receipts⟩ := ObservationAxis.receipt (insert b.decoder S)
  obtain ⟨n,iso⟩ := FiniteSplit.isolate_finset old
  let m := max k (max l n)
  obtain ⟨p,signs,eq⟩ := LivePairs.levels.mp (DefectStream.opposite.mpr source) m
  have no := receipts _ ((le_max_left _ _).trans (le_max_right _ _)) p signs eq
  have matchK := lower (show k ≤ m from le_max_left _ _) eq
  have eqN := lower (show n ≤ m from (le_max_right _ _).trans (le_max_right _ _)) eq
  refine ⟨p.1,?_,signs.1,fun f hf => no f (Finset.mem_insert_of_mem hf),?_,?_⟩
  · intro before;exact signs.2 ((iso _ before _ eqN.symm).symm ▸ signs.1)
  · exact fun w goodW s => no _ (Finset.mem_insert_self _ _) (b.recover _ w goodW s)
  · rw [matchK];exact all_dead k _ signs.2

/-- The eight roots may be required to be distinct. Here they need not
have a common formula. The chapter's stronger same-formula augmentation
uses a fresh deletion experiment, not this choice of eight roots. -/
theorem packet (source : ∃ u v, opposed u v) (k : ℕ) (S : Finset Program) (b : Screen) :
    ∃ a : Corner → Query, Function.Injective a ∧ OutsideCut.missWord S a=1 ∧
    ∀ i, yes (a i) ∧ safe (a i) b ∧ Sealed k Set.univ (view k (a i)) := by
  let A : Set Query := {q | yes q ∧ miss S q ∧ safe q b ∧ Sealed k Set.univ (view k q)}
  have inf : A.Infinite := by
    intro finite
    obtain ⟨x,no,ok⟩ := together source k S b finite.toFinset
    exact no (finite.mem_toFinset.mpr ok)
  let e := inf.natEmbedding
  let j := Fintype.equivFin Corner
  let a : Corner → Query := fun i => e (j i).val
  have good (i) : a i ∈ A := (e (j i).val).property
  refine ⟨a,?_,(OutsideCut.allEight _ _).mpr (fun i => (good i).2.1),?_⟩
  · intro i j' h;exact j.injective (Fin.ext (e.injective (Subtype.ext h)))
  · exact fun i => ⟨(good i).1,(good i).2.2⟩

theorem iff_packet (b : Screen) :
    (∃ u v, opposed u v) ↔ ∀ k S, ∃ a : Corner → Query, Function.Injective a ∧
      OutsideCut.missWord S a=1 ∧
      ∀ i, yes (a i) ∧ safe (a i) b ∧ Sealed k Set.univ (view k (a i)) := by
  constructor
  · exact fun h k S => packet h k S b
  · intro h;apply LocalExit.criterion.mp;intro k
    obtain ⟨a,_,_,both⟩ := h k ∅
    exact ⟨a origin,(both origin).1,(both origin).2.2⟩
end
end CommonSource
