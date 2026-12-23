import FiberReturn

/-!
# Mutual components of the program graph

Vertices need not be determined by their labels. A mutual edge exchanges the
output and target functions, and two addresses suffice to rule out both ways
of matching two pairs of functions. No finiteness or order on the values is
needed.
-/

namespace ProgramGraph

structure Label (A B : Type) where
  out : A → B
  target : A → B

variable {V A B : Type}

def Arrow (p q : Label A B) : Prop := q.out = p.target

def Mutual (p q : Label A B) : Prop := Arrow p q ∧ Arrow q p

/-- The orientation may change, but it must be the same at every address. -/
def SwapEq (p q : Label A B) : Prop :=
  (p.out = q.out ∧ p.target = q.target) ∨ (p.out = q.target ∧ p.target = q.out)

/-- Components use mutual edges only, not arbitrary directed paths. -/
def Linked (lab : V → Label A B) (v w : V) : Prop :=
  Relation.EqvGen (fun x y => Mutual (lab x) (lab y)) v w

variable {lab : V → Label A B} {v w : V}

/-- A predicate preserved by mutual steps is constant on a component. -/
theorem Linked.invariant (h : Linked lab v w) {P : V → Prop}
    (step : ∀ x y, Mutual (lab x) (lab y) → P x → P y) : P v ↔ P w := by
  unfold Linked at h
  induction h with
  | rel x y e => exact ⟨step x y e, step y x ⟨e.2, e.1⟩⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Linked.swapEq (h : Linked lab v w) : SwapEq (lab v) (lab w) := by
  refine (h.invariant (P := fun x => SwapEq (lab v) (lab x)) ?_).mp (Or.inl ⟨rfl, rfl⟩)
  rintro x y ⟨e, f⟩ (⟨a, b⟩ | ⟨a, b⟩)
  · exact Or.inr ⟨a.trans f, b.trans (Eq.symm e)⟩
  · exact Or.inl ⟨a.trans (Eq.symm e), b.trans f⟩

/-- Opposite orientations are adjacent. Equal orientations can use the
same reverse representative, so only the first vertex needs a partner. -/
theorem linked_iff_swapEq (hv : ∃ z, Mutual (lab v) (lab z)) :
    Linked lab v w ↔ SwapEq (lab v) (lab w) := by
  refine ⟨Linked.swapEq, ?_⟩
  obtain ⟨z, hz⟩ := hv
  unfold Linked
  rintro (⟨a, b⟩ | ⟨a, b⟩)
  · have hzw : Mutual (lab z) (lab w) := ⟨a.symm.trans hz.2, Eq.trans hz.1 b⟩
    exact .trans v z w (.rel v z hz) (.rel z w hzw)
  · exact .rel v w ⟨b.symm, a⟩

theorem linked_iff_eq_of_isolated (hv : ¬ ∃ z, Mutual (lab v) (lab z)) :
    Linked lab v w ↔ v = w := by
  constructor
  · intro h
    refine (h.invariant (P := fun x => v = x) ?_).mp rfl
    rintro x y e rfl
    exact (hv ⟨y, e⟩).elim
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- Distinct isolated copies can have identical ordered labels. -/
theorem isolated_copies :
    ∃ l : Bool → Label Unit Bool, l false = l true ∧ ¬ Linked l false true := by
  let l : Bool → Label Unit Bool := fun _ => ⟨fun _ => false, fun _ => true⟩
  have hv : ¬ ∃ z, Mutual (l false) (l z) := by
    rintro ⟨z, e, _⟩
    exact Bool.false_ne_true (congrFun e ())
  exact ⟨l, rfl, fun h => Bool.false_ne_true ((linked_iff_eq_of_isolated hv).mp h)⟩

/-- Count mutual steps, allowing repeated vertices. -/
inductive Walk (lab : V → Label A B) : Nat → V → V → Prop
  | nil (x : V) : Walk lab 0 x x
  | cons {n : Nat} {x y z : V} :
      Mutual (lab x) (lab y) → Walk lab n y z → Walk lab (n + 1) x z

/-- Removing two initial steps preserves both functions at the start. -/
theorem mutual_of_odd_walk {k : Nat} (h : Walk lab (2 * k + 1) v w) :
    Mutual (lab v) (lab w) := by
  induction k generalizing v with
  | zero =>
    cases h with
    | cons e rest =>
      cases rest
      exact e
  | succ k ih =>
    rw [Nat.mul_succ] at h
    cases h with
    | cons a rest =>
      cases rest with
      | cons b tail =>
        have c := ih tail
        exact ⟨Eq.trans c.1 (Eq.trans (Eq.symm b.2) a.1),
               Eq.trans a.2 (Eq.trans (Eq.symm b.1) c.2)⟩

theorem self_loop_of_odd_walk {k : Nat} (h : Walk lab (2 * k + 1) v v) :
    Arrow (lab v) (lab v) :=
  (mutual_of_odd_walk h).1

/-- Restrict both functions to the same two addresses, in the same order. -/
def window (p : Label A B) (u v : A) : Label Bool B :=
  ⟨fun b => p.out (if b then v else u), fun b => p.target (if b then v else u)⟩

theorem SwapEq.window {p q : Label A B} (h : SwapEq p q) (u v : A) :
    SwapEq (window p u v) (window q u v) := by
  let select (f : A → B) := fun t : Bool => f (if t then v else u)
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨congrArg select a,congrArg select b⟩
  · exact Or.inr ⟨congrArg select a,congrArg select b⟩

private theorem mismatch_at {f g r s : A → B} (h : ¬ (f = g ∧ r = s)) :
    ∃ u, ¬ (f u = g u ∧ r u = s u) := by
  apply not_forall.mp
  intro e
  exact h ⟨funext fun u => (e u).1, funext fun u => (e u).2⟩

/-- Choose one address against the direct matching and another against
 the reversed matching. The two addresses need not be distinct. -/
theorem not_swapEq_iff_window (p q : Label A B) :
    ¬ SwapEq p q ↔ ∃ u v, ¬ SwapEq (window p u v) (window q u v) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := mismatch_at (fun e => h (Or.inl e))
    obtain ⟨v, hv⟩ := mismatch_at (fun e => h (Or.inr e))
    refine ⟨u, v, ?_⟩
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact hu ⟨congrFun a false, congrFun b false⟩
    · exact hv ⟨congrFun a true, congrFun b true⟩
  · rintro ⟨u, v, h⟩ e
    exact h (e.window u v)

theorem not_linked_iff_window (hv : ∃ z, Mutual (lab v) (lab z)) :
    ¬ Linked lab v w ↔ ∃ a b, ¬ SwapEq (window (lab v) a b) (window (lab w) a b) := by
  rw [linked_iff_swapEq hv]
  exact not_swapEq_iff_window _ _

/-- Constants and the identity/complement pair have the same multiset at
 each address, but a matching at one address fails at the other. -/
theorem one_address_insufficient :
    ∃ p q : Label Bool Bool,
      (∀ u, ({p.out u, p.target u} : Multiset Bool) = {q.out u, q.target u}) ∧
      ¬ SwapEq p q := by
  let p : Label Bool Bool := ⟨fun _ => false, fun _ => true⟩
  let q : Label Bool Bool := ⟨fun u => u, fun u => !u⟩
  refine ⟨p, q, ?_, ?_⟩
  · intro u
    cases u
    · rfl
    · exact Multiset.pair_comm false true
  · rintro (⟨e, _⟩ | ⟨e, _⟩)
    · exact Bool.false_ne_true (congrFun e true)
    · exact Bool.false_ne_true (congrFun e false)

end ProgramGraph
