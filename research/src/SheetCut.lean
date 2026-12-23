import CutAlgebra
import TwoLaps
import VisibleSheet

/-! Cut the actual historical involution from MobiusContext at the
central rung. This is a coordinate decomposition of tagged histories,
not a claim that a topological Möbius band is orientable. -/
namespace BarrierRoundTrip.Cut
open Weave.OddCube (Filling origin)
open Weave.Cauchy (encode encode_injective)
open TwoLaps
open scoped Classical
noncomputable section

def phase (X : Memory.Table) := X.rungs 0
abbrev Ground := {X : Memory.Table // phase X = false}
def untwist (X : Memory.Table) := if phase X then other X else X

theorem turns (X : Memory.Table) : phase (other X) = !phase X := opposite X

theorem grounded (X : Memory.Table) : phase (untwist X) = false := by
  unfold untwist
  cases h : phase X <;> simp [turns,h]

theorem same_base (X : Memory.Table) : untwist (other X) = untwist X := by
  simp only [untwist,turns,square]
  cases phase X <;> rfl

def cutHistory : Memory.Table ≃ Ground × Bool where
  toFun X := (⟨untwist X,grounded X⟩,phase X)
  invFun p := pairOf p.1.val p.2
  left_inv X := by
    change pairOf (untwist X) (phase X) = X
    unfold pairOf untwist
    cases phase X <;> simp [square]
  right_inv := by
    rintro ⟨⟨X,ground⟩,b⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · change untwist (pairOf X b) = X
      cases b <;> simp [pairOf,untwist,turns,ground,square]
    · change phase (pairOf X b) = b
      cases b <;> simp [pairOf,turns,ground]

theorem history_flip (X : Memory.Table) :
    cutHistory (other X) = ((cutHistory X).1,!(cutHistory X).2) :=
  Prod.ext (Subtype.ext (same_base X)) (turns X)

theorem no_single_sheet (X : Memory.Table) (n : ℕ) :
    ¬ ∀ i a, (pairOf X false).rails i a = (pairOf X true).rails i a :=
  no_descent (all_radii X n)

/-- The two involutions can be corrected with one RELATIVE coordinate.
The history bit need not be given a fixed global name. -/
def orient (b : Bool) (r : Filling) := if b then J r else r
def relative (X : Memory.Table) (r : Filling) := orient (phase X) r

theorem orient_twice (b : Bool) (r : Filling) : orient b (orient b r) = r := by
  cases b <;> simp [orient,twice]

theorem relative_flip (X : Memory.Table) (r : Filling) :
    relative (other X) (J r) = relative X r := by
  rw [relative,turns,relative]
  cases phase X <;> simp [orient,twice]

/-- The only ambiguity after aligning is the simultaneous flip, with
no additional identifications. This is a complete invariant of that action. -/
theorem same_iff (X Y : Memory.Table) (r s : Filling) :
    untwist X = untwist Y ∧ relative X r = relative Y s ↔
      (Y=X ∧ s=r) ∨ (Y = other X ∧ s=J r) := by
  constructor
  · rintro ⟨g,h⟩
    by_cases eq : phase Y = phase X
    · have ident : Y=X := cutHistory.injective (Prod.ext (Subtype.ext g.symm) eq)
      subst Y
      exact Or.inl ⟨rfl,(orient_twice (phase X) s).symm.trans
        ((congrArg (orient (phase X)) h.symm).trans (orient_twice _ _))⟩
    · have ne : phase Y = !phase X :=
        (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ eq
      have ident : Y = other X := cutHistory.injective
        (Prod.ext (Subtype.ext (g.symm.trans (same_base X).symm)) (ne.trans (turns X).symm))
      subst Y
      have both := h.symm.trans (relative_flip X r).symm
      exact Or.inr ⟨rfl,(orient_twice (phase (other X)) s).symm.trans
        ((congrArg (orient (phase (other X))) both).trans (orient_twice _ _))⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨rfl,rfl⟩
    · exact ⟨(same_base X).symm,(relative_flip X r).symm⟩

/-- K15 already has different values at 000 and 001. Transport the
ordered anchor with the payload, and its first bit fixes the orientation. -/
theorem marker (b : Bool) (r : Filling) :
    orient ((orient b K15Code.f) origin) (orient b r) = r := by
  have read : (orient b K15Code.f) origin = b := by cases b <;> rfl
  rw [read,orient_twice]

theorem marked_word (b c : Bool) :
    encode (orient b K15Code.f) = encode (orient c K15Code.f) ↔ b=c := by
  constructor
  · intro eq
    have e := congrFun (encode_injective eq) origin
    have tag (z : Bool) : (orient z K15Code.f) origin = z := by cases z <;> rfl
    exact (tag b).symm.trans (e.trans (tag c))
  · rintro rfl;rfl

end
end BarrierRoundTrip.Cut
#print axioms BarrierRoundTrip.Cut.history_flip
#print axioms BarrierRoundTrip.Cut.same_iff
#print axioms BarrierRoundTrip.Cut.marker
#print axioms BarrierRoundTrip.Cut.marked_word
