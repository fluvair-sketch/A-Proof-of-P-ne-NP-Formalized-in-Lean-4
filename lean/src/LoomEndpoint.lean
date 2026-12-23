import NoShortcut

/-! # One recurrent point and a full family of original nested challenge histories

Nothing in this module introduces a bound on the amount of polynomial time
of the hypothetical solver. The true unresolved existence is isolated in `criterion`.
-/
namespace LoomEndpoint
open PNP LivePairs LiveFork OnePoint FixedTests Track Orbit Filter
open NoShortcut
open scoped Classical
noncomputable section

/-- An ordinary board at one resolution. All the marked parents extend
to the same witness. The dead control need not lie on that formula. -/
structure Page (z : Point) (k : ℕ) where
  n : ℕ
  long : k ≤ n
  t : Thread n
  dead : Query
  falseSide : ¬ yes dead
  parents : ∀ i, Close k (t.parent i) z
  agreement : ∀ i, view k (t.parent i) = view k dead
  children : ∀ i b, view k (child (t.parent i) b) = view k (child dead b)

theorem pages {z : Point} (h : Landing z z) : Nonempty (∀ k, Page z k) := by
  choose n t neg large no data using (fun k => Dictionary.children h k k)
  exact ⟨fun k => ⟨n k,large k,t k,neg k,no k,fun i => (data k i).1,
    fun i => (data k i).2.1,fun i => (data k i).2.2⟩⟩

theorem center {z : Point} (page : ∀ k, Page z k) : Switch z ∧ Exceptional z := by
  have bit (b : Bool) : z ∈ side (parents b) := by
    apply close_side
    intro k
    let p := page (k+1)
    obtain ⟨i,e⟩ := both_bits p.t ((show 1 ≤ k+1 by omega).trans p.long) b
    have a : Forced (p.t.parent i) (p.t.bit i) := p.t.forced i
    exact ⟨p.t.parent i,e ▸ a,fun j hj => p.parents i j (hj.trans (Nat.le_succ k))⟩
  have sub : parents false ⊆ OnePoint.pos := fun _ h => positive h
  refine ⟨⟨bit false,bit true⟩,closure_mono (Set.image_mono sub) (bit false),?_⟩
  apply close_side
  intro k
  let p := page k
  refine ⟨p.dead,p.falseSide,?_⟩
  intro j le
  exact ((entry_eq j _ _).mpr (lower le (p.agreement 0).symm)).trans (p.parents 0 j le)

/-- Even a fixed predictor that never attempts a complete witness cannot
compute the later return prefix from an earlier one, beyond its own level. -/
theorem escape {z : Point} (page : ∀ k, Page z k) (f : Program) :
    ∀ᶠ k in atTop, ∀ i,
      ¬ Follow.Ext ((page k).t.parent i) (f.1 (packed ((page k).t.parent i))) ∧
      ∀ j, i < j → f.1 (packed ((page k).t.parent i)) ≠ ((page k).t.parent j).2 := by
  refine ((HardAnswers.rejects_eventually f.val f.property).and (on_thread f)).mono ?_
  intro k facts i
  let p := page k
  refine ⟨facts.1 z (Or.inl (center page).2) _ (p.parents i k le_rfl),?_⟩
  exact fun j le => facts.2 p.n p.t i j le ((p.agreement i).trans (p.agreement j).symm)

/-- A single witness sequence, fixed before the (arbitrary) programs.
Every index at the same stage is protected by the same equality of reports. -/
theorem criterion : ArithmeticTransfer.SourceTransfer ↔
    ∃ (z : Point) (page : ∀ k, Page z k), Switch z ∧ Exceptional z ∧
      ∀ f : Program, ∀ᶠ k in atTop, ∀ i,
        ¬ Follow.Ext ((page k).t.parent i) (f.1 (packed ((page k).t.parent i))) ∧
        ∀ j, i < j → f.1 (packed ((page k).t.parent i)) ≠ ((page k).t.parent j).2 := by
  constructor
  · intro src
    obtain ⟨z,h⟩ := Dictionary.recurrent.mp src
    obtain ⟨page⟩ := pages h
    exact ⟨z,page,(triple h).1,(triple h).2,escape page⟩
  · rintro ⟨z,_,_,hard,_⟩
    exact one_point.mpr ⟨z,hard⟩

/-- One exceptional point can be required to contain all three kinds of
real representatives, not only the two positive parent classes. -/
theorem one_point_iff : ArithmeticTransfer.SourceTransfer ↔
    ∃ z, z ∈ side (parents false) ∧ z ∈ side (parents true) ∧ z ∈ side OnePoint.neg := by
  constructor
  · intro h
    obtain ⟨z,sw,hard⟩ := three_closures.mp h
    exact ⟨z,sw.1,sw.2,hard.2⟩
  · rintro ⟨z,a,b,_⟩
    exact one_switch.mpr ⟨z,a,b⟩

/-- The link to the original theorem is conditional: it requires an
actual page at every resolution. -/
theorem if_available {z : Point} (page : ∀ k, Page z k) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP ∧ ¬ Branches.LocalMove z := by
  have sw := (center page).1
  have src := one_switch.mpr ⟨z,sw⟩
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src,(Branches.local_iff z).mp sw⟩
end
end LoomEndpoint
