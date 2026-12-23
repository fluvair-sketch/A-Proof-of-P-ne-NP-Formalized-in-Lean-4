import ForkCover

/-! # One point of the complete observation space

A line is admitted in the germ when one locally constant answer works for
all active queries of some neighborhood. Different lines may initially
use different neighborhoods. Their number is finite; no open set may be
silently shrunk separately for different inputs to one line.
-/
namespace GermSquare
open MagicGrid ForkCover LivePairs LiveFork OnePoint Orbit PNP
open scoped Classical
noncomputable section

def cell (z : Point) (k : ℕ) : Set Query := {q | Close k q z}

def germ (z : Point) (c : Context) (t : Triple) :=
  ∃ k : ℕ, common (cell z k) c t

theorem persistent (z : Point) : Switch z ↔ ∀ k, mixed (cell z k) := by
  constructor
  · intro sw k b
    have mem : z ∈ side (parents b) := by cases b;exact sw.1;exact sw.2
    obtain ⟨q,h,e⟩ := realize mem k
    exact ⟨q,e,h⟩
  · intro h
    have mem (b) : z ∈ side (parents b) := by
      apply close_side
      intro k
      obtain ⟨q,e,f⟩ := h k b
      exact ⟨q,f,e⟩
    exact ⟨mem false,mem true⟩

theorem local_law (z : Point) (c : Context) (t : Triple) (h : pm c t) : germ z c t :=
  ⟨0,all_pm _ _ _ h⟩

theorem marginal (z : Point) (c : Context) (i : Idx) (v : Bool) :
    ∃ t, germ z c t ∧ t i = v := by
  obtain ⟨t,h,e⟩ := full_marginal c i v
  exact ⟨t,local_law _ _ _ h,e⟩

/-- Diagnostics when the conditional obstruction actually occurs. -/
theorem equal_pm {z : Point} (h : Switch z) (c : Context) (t : Triple) :
    germ z c t ↔ pm c t := by
  constructor
  · rintro ⟨k,e⟩
    exact (exact_pm ((persistent _).mp h k) c t).mp e
  · exact local_law z c t

theorem proper_lift (z : Point) (omitLine : Context) :
    ∃ X, ∀ c, c ≠ omitLine → germ z c (see X c) :=
  ⟨puncture omitLine,fun c ne => local_law z c _ ((one_fault omitLine c).mpr ne)⟩

/-- The local system is strongly contextual exactly at a switch. -/
theorem at_point (z : Point) : strong (germ z) ↔ Switch z := by
  constructor
  · intro h
    rw [persistent]
    intro k
    apply (obstruction _).mp
    refine ⟨ForkCover.marginal _,?_⟩
    rintro ⟨X,e⟩
    exact h.2 ⟨X,fun c => ⟨k,e c⟩⟩
  · intro h
    refine ⟨marginal z,?_⟩
    rintro ⟨X,e⟩
    exact no_table X fun c => (equal_pm h c _).mp (e c)

theorem point_iff (z : Point) : ¬ sectionOf (germ z) ↔ ¬ Branches.LocalMove z := by
  rw [← Branches.local_iff,← at_point]
  exact ⟨fun h => ⟨marginal _,h⟩,And.right⟩

theorem characterized (z : Point) : Switch z ↔ ∀ c t, germ z c t ↔ pm c t := by
  refine ⟨fun h => equal_pm h,fun h => (at_point _).mp ⟨marginal _,?_⟩⟩
  rintro ⟨X,ok⟩
  exact no_table X (fun c => (h c _).mp (ok c))

theorem criterion : ArithmeticTransfer.SourceTransfer ↔ ∃ z, strong (germ z) := by
  rw [one_switch]
  exact exists_congr fun z => (at_point z).symm

/-- A globally contextual germ cannot occur at the actual profile of a
single finite query. The input-dependent choice of a finite level matters. -/
theorem no_finite (q : Query) : ¬ strong (germ (profile q)) := by
  intro h
  obtain ⟨k,isolates⟩ := FiniteSplit.isolate q
  have fix (b : Bool) : Forced q b := by
    obtain ⟨x,e,f⟩ := (persistent _).mp ((at_point _).mp h) k b
    have eq : x = q := isolates x ((entry_eq k _ _).mp (e k le_rfl))
    exact eq ▸ f
  exact Bool.false_ne_true (((fix true).2 false).mp (((fix false).2 false).mpr rfl))
end
end GermSquare
