import Reading

/-! # Why hiding every ticket does not make a hard forced fork

The coarse experiment reserves a proposed direction and asks whether
S contains any supporting history. In a SAT implementation existential
choices must be placed AFTER the proposed direction to obtain this meaning.
This is not an operation that rewrites an already observed physical word.
-/
namespace Erase
open Reading LivePairs Follow FixedTests
open scoped Classical
noncomputable section

def direction (q : Query) (a b : Bool) (u : Ticket) := (a ^^ b) ^^ check q u

theorem decodes (q : Query) (a b d : Bool) (u : Ticket) :
    record q d a u = (a,b) ↔ direction q a b u = d := by
  unfold record direction
  cases a <;> cases b <;> cases d <;> cases check q u <;> decide

def can (q : Query) (a b : Bool) (S : Set Ticket) (d : Bool) :=
  ∃ u ∈ S, record q d a u = (a,b)

def unique (q : Query) (a b : Bool) (S : Set Ticket) (d : Bool) :=
  ∀ c, can q a b S c ↔ c = d

theorem exact_cell (q : Query) (a b : Bool) (S : Set Ticket) (d : Bool) :
    unique q a b S d ↔ S.Nonempty ∧ ∀ u ∈ S, direction q a b u = d := by
  constructor
  · intro h
    obtain ⟨w,hw,_⟩ := (h d).mpr rfl
    exact ⟨⟨w,hw⟩,fun u hu => (h _).mp ⟨u,hu,(decodes _ _ _ _ _).mpr rfl⟩⟩
  · rintro ⟨⟨w,hw⟩,h⟩ c
    constructor
    · rintro ⟨u,hu,hit⟩
      exact ((decodes _ _ _ _ _).mp hit).symm.trans (h u hu)
    · rintro rfl
      exact ⟨w,hw,(decodes _ _ _ _ _).mpr (h _ hw)⟩

/-- A unique bit requires homogeneity of the entire remaining ticket fiber,
not uniqueness of the ticket itself. -/
theorem homogeneous (q : Query) (a b : Bool) (S : Set Ticket) :
    (∃ d, unique q a b S d) ↔ S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, check q u = check q v := by
  have cancel (x y : Bool) : ((a ^^ b) ^^ x) = ((a ^^ b) ^^ y) ↔ x=y := by
    cases a <;> cases b <;> cases x <;> cases y <;> decide
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨ne,all⟩ := (exact_cell _ _ _ _ _).mp h
    exact ⟨ne,fun u hu v hv => (cancel _ _).mp ((all u hu).trans (all v hv).symm)⟩
  · rintro ⟨⟨x,hx⟩,const⟩
    exact ⟨direction q a b x,(exact_cell _ _ _ _ _).mpr
      ⟨⟨x,hx⟩,fun u hu => (cancel _ _).mpr (const _ hu _ hx)⟩⟩

/-- Any publicly selected allowed element suffices to read the common bit.
In particular, if the dummy survives, the answer is just public parity. -/
theorem default_side {q : Query} {a b d : Bool} {S : Set Ticket}
    (h : unique q a b S d) (free : dummy ∈ S) : d = (a ^^ b) := by
  have e := ((exact_cell _ _ _ _ _).mp h).2 _ free
  rw [direction,zero,Bool.xor_false] at e
  exact e.symm

/-- Erasure retains a trivial possible direction on every query, and adds
the opposite direction precisely when a source witness exists. -/
theorem erase_all (q : Query) (a b d : Bool) :
    can q a b Set.univ d ↔ d = (a ^^ b) ∨ yes q := by
  constructor
  · rintro ⟨u,_,h⟩
    have e := (decodes _ _ _ _ _).mp h
    unfold direction at e
    by_cases hu : valid q u
    · exact Or.inr ⟨_,hu.2⟩
    · rw [check,decide_eq_false hu,Bool.xor_false] at e
      exact Or.inl e.symm
  · intro h
    by_cases same : d = (a ^^ b)
    · refine ⟨dummy,Set.mem_univ _,(decodes _ _ _ _ _).mpr ?_⟩
      rw [direction,zero,Bool.xor_false,same]
    · obtain ⟨w,hw,pre⟩ := h.resolve_left same
      refine ⟨(true,w),Set.mem_univ _,(decodes _ _ _ _ _).mpr ?_⟩
      rw [direction,(positive _ _).mpr ⟨hw,pre⟩]
      revert same
      cases a <;> cases b <;> cases d <;> decide

theorem live_tie (q : Query) (a b : Bool) (h : yes q) :
    (∀ d, can q a b Set.univ d) ∧ ¬ ∃ d, unique q a b Set.univ d := by
  have all (d : Bool) : can q a b Set.univ d := (erase_all _ _ _ _).mpr (Or.inr h)
  refine ⟨all,?_⟩
  rintro ⟨d,h⟩
  exact Bool.false_ne_true (((h false).mp (all false)).trans ((h true).mp (all true)).symm)
end
end Erase
