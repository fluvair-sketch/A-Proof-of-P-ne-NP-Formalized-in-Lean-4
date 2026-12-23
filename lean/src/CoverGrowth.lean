import VisibleSheet

/-! # The old cover is not discarded when a larger ring is published

Write only the two horizontal cut values. At any pillar the common rung
is read back from the top lane. The horizontal relation is necessary and
sufficient. The four continuations of each ledger are parametrized by the
two new rung bits on the first sheet, not by four different old ledgers.
-/
namespace CoverGrowth
open Memory TwistSeal TwoLaps

def advance (i : ℤ) (u : Rail) (r : Bool) : Rail := fun a => (u a ^^ r) ^^ charge i a

theorem determines (i : ℤ) (u v : Rail) (r : Bool) :
    (∀ a, ((u a ^^ v a) ^^ r) = charge i a) ↔ v = advance i u r := by
  constructor
  · intro h
    funext a
    exact (by decide : ∀ x y z c : Bool, ((x ^^ y) ^^ z) = c → y = ((x ^^ z) ^^ c)) _ _ _ _ (h a)
  · rintro rfl a
    exact (by decide : ∀ x z c : Bool, ((x ^^ ((x ^^ z) ^^ c)) ^^ z) = c) _ _ _

theorem inverse (i : ℤ) (u : Rail) (r : Bool) : advance i (advance i u r) r = u := by
  funext a
  exact (by decide : ∀ x z c : Bool, ((((x ^^ z) ^^ c) ^^ z) ^^ c) = x) _ _ _

abbrev Link := Rail × Rail
abbrev Insert := Bool × Bool

def extend (n : ℕ) (L : Link) (r : Insert) : Link :=
  (advance (-((n+1:ℕ):ℤ)) L.1 r.1,advance ((n+1:ℕ):ℤ) L.2 r.2)

def passes (n : ℕ) (L V : Link) (r : Insert) :=
  (∀ a, ((V.1 a ^^ L.1 a) ^^ r.1) = charge (-((n+1:ℕ):ℤ)) a) ∧
  (∀ a, ((L.2 a ^^ V.2 a) ^^ r.2) = charge ((n+1:ℕ):ℤ) a)

theorem unique (n : ℕ) (L : Link) (r : Insert) : ∃! V, passes n L V r := by
  refine ⟨extend n L r,?_,?_⟩
  · change passes n L (extend n L r) r
    rw [passes,determines,determines]
    exact ⟨(inverse _ _ _).symm,rfl⟩
  · intro V h
    change passes n L V r at h
    rw [passes,determines,determines] at h
    exact Prod.ext (by rw [extend,h.1];simp only [inverse]) h.2

theorem four_choices (n : ℕ) (L : Link) :
    Fintype.card Insert = 4 ∧ Function.Injective (extend n L) ∧
      ∀ r, passes n L (extend n L r) r := by
  refine ⟨by decide,?_,?_⟩
  · intro u v eq
    have cancel : ∀ x a b c : Bool, ((x ^^ a) ^^ c) = ((x ^^ b) ^^ c) → a=b := by decide
    exact Prod.ext (cancel _ _ _ _ (congrFun (congrArg Prod.fst eq) false))
      (cancel _ _ _ _ (congrFun (congrArg Prod.snd eq) false))
  · intro r
    rw [passes,determines,determines]
    exact ⟨(inverse _ _ _).symm,rfl⟩
end CoverGrowth
