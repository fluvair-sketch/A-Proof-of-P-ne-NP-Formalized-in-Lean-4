import Branches
import SharedKey

/-!
# Pure cross-board loss and a single undecidable-move germ

All raw inputs are the existing prefix queries. Two local choices may be
perfect, while a common decoder cannot agree with both. One common P-test
on the input is enough to rule out a purported construction if it tells the
forced left and forced right families apart.
-/
namespace CrossEndpoint
open PNP LivePairs LiveFork SameCenter OnePoint Checker Branches Transport
open UniversalDirection FixedTests PivotFiber JoinedMenu
open Filter Topology
open scoped Classical
noncomputable section

def signs (a : Pair) (i : Cell) := label (Checker.cell a i)

def aligned (k : ℕ) (a : Pair) := Cross a ∧ same k a ∧ Matched (names k a)

theorem checker_truth {a : Pair} (h : Cross a) : signs a = sign :=
  funext (labels h)

/-- Every term is measured on the four actual child queries. `row` is a
control label only. It is NOT present in the common observation map. -/
theorem pure_defect {k : ℕ} {a : Pair} (h : aligned k a) :
    yes a.1 ∧ yes a.2 ∧ a.1.1 ≠ a.2.1 ∧
    score (fun i => (i.1,names k a i)) (signs a) = 1 ∧
    score (names k a) (signs a) = 0 ∧
    (∀ d : List ℕ → ℚ, (∑ i, signs a i * d (names k a i)) = 0) ∧
    (∀ d : List ℕ → Bool,
      (∑ i : Cell, if (d (names k a i) = true ↔ yes (Checker.cell a i)) then 0 else 1) = (2 : ℕ)) ∧
    (∀ x : Cell → Bool, SharedKey.reads (SharedKey.add (names k a) x) ↔
      ∀ b, x (false,b) ≠ x (true,b)) := by
  obtain ⟨cross,_,m⟩ := h
  rw [checker_truth cross]
  refine ⟨positive cross.1,positive cross.2.1,different cross,(energy m).2.1,(energy m).1,
    orthogonal m,?_,SharedKey.criterion m⟩
  intro d
  simpa only [Checker.cell,entries cross] using two_errors m d

/-- If a genuine last repair solves a crossing, it must separate the two
rows in *each* column in which all earlier observations agree. -/
theorem repair_cost {k : ℕ} {s : List TriangleSimulation.Probe} {t : TriangleSimulation.Probe}
    (last : Last k s t) {a : Pair} (cross : Cross a) (b : Bool)
    (old : before k s (child a.1 b) = before k s (child a.2 b)) :
    single t (child a.1 b) ≠ single t (child a.2 b) := by
  intro extra
  have h := after_suffices last (child a.1 b) (child a.2 b) (Prod.ext old extra)
  have bad := (cross.1.2 b).symm.trans (h.trans (cross.2.1.2 b))
  cases b <;> simp at bad

/-- Same pair sequence for all input transformations. Only the stage
at which their outputs agree at a given level depends on the transformation.
The formulas on the two sides, and their lengths, need not stay fixed. -/
theorem stream {z : Point} (sw : Switch z) :
    ∃ v : ℕ → Pair, (∀ n, Cross (v n) ∧ n < (v n).1.1.length) ∧
      Tendsto (fun n => JointLimit.both (v n)) atTop (𝓝 (z,z)) ∧
      (∀ g ∈ Complexity.FP, ∀ k, ∀ᶠ n in atTop,
        TriangleSimulation.signature k (g (packed (v n).1)) =
        TriangleSimulation.signature k (g (packed (v n).2))) ∧
      (∃ K, ∀ k ≥ K, ∀ᶠ n in atTop, aligned k (v n)) := by
  choose v cross large matchBoth using fun n => pair_at sw n n
  have eventuallySame (k : ℕ) : ∀ᶠ n in atTop, same k (v n) := by
    refine (eventually_ge_atTop k).mono fun n le => ?_
    obtain ⟨l,r⟩ := matchBoth n k le
    exact (entry_eq k _ _).mp (l.trans r.symm)
  refine ⟨v,fun n => ⟨cross n,large n⟩,?_,?_,?_⟩
  · have l : Tendsto (fun n => profile (v n).1) atTop (𝓝 z) :=
      tendsto_pi_nhds.mpr fun k => tendsto_nhds_of_eventually_eq
        ((eventually_ge_atTop k).mono (fun n le => (matchBoth n k le).1))
    have r : Tendsto (fun n => profile (v n).2) atTop (𝓝 z) :=
      tendsto_pi_nhds.mpr fun k => tendsto_nhds_of_eventually_eq
        ((eventually_ge_atTop k).mono (fun n le => (matchBoth n k le).2))
    exact l.prodMk_nhds r
  · intro g hg k
    obtain ⟨m,hm⟩ := modulus hg k
    exact (eventuallySame m).mono fun _ e => hm _ _ e
  · obtain ⟨K,bit⟩ := bit_level
    refine ⟨K,?_⟩
    intro k le
    obtain ⟨m,hm⟩ := next_bit k
    exact ((eventuallySame k).and (eventuallySame m)).mono fun n h =>
      ⟨cross n,h.1,hm _ _ h.2,fun he => Bool.false_ne_true
        (bit k le (v n).1 (v n).1 false true he)⟩

/-- One point in the completion of the positive parents. The point is
not asserted to be a real query or to have an assigned absolute truth. -/
theorem one_class : ArithmeticTransfer.SourceTransfer ↔
    ∃ z : Point, z ∈ side OnePoint.pos ∧ (∀ q, profile q ≠ z) ∧ ¬ LocalMove z := by
  constructor
  · intro src
    obtain ⟨z,sw⟩ := one_switch.mp src
    have inc : parents false ⊆ OnePoint.pos := fun _ h => positive h
    exact ⟨z,closure_mono (Set.image_mono inc) sw.1,not_real sw,(local_iff _).mp sw⟩
  · rintro ⟨z,_,_,h⟩
    exact one_local_failure.mpr ⟨z,h⟩

/-- Conditional, not an unconditional proof of the premise. -/
theorem from_one {z : Point} (stuck : ¬ LocalMove z) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP ∧
      ∃ u v : Point, u ≠ v ∧ Exceptional u ∧ Exceptional v ∧
      ImageAt z (fun p => child p false) u ∧ ImageAt z (fun p => child p true) v := by
  have src := one_local_failure.mpr ⟨z,stuck⟩
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src,two_children ((local_iff _).mpr stuck)⟩

theorem equivalences :
    (ArithmeticTransfer.SourceTransfer ↔ PrefixLanguage.language ∉ Complexity.P) ∧
    ((PrefixLanguage.language ∉ Complexity.P) ↔ ∃ z, Switch z) ∧
    ((∃ z, Switch z) ↔ ∃ z, ¬ LocalMove z) ∧
    ((∃ z, ¬ LocalMove z) ↔ JointLimit.Contact {a | Cross a}) ∧
    (JointLimit.Contact {a | Cross a} ↔
      ∃ K, ∀ k ≥ K, ∀ N, ∃ a, N < a.1.1.length ∧ aligned k a) := by
  refine ⟨r1_language,r1_language.symm.trans one_switch,one_switch.symm.trans one_local_failure,
    one_local_failure.symm.trans one_joint,?_⟩
  rw [← one_joint,synchronized]
  simp only [aligned,and_left_comm,and_comm,and_assoc]
end
end CrossEndpoint
