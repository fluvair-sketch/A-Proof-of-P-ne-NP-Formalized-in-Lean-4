import FeedbackNegative
import KnotBraid

/-! An edge reverses polarity exactly when the output variation and the input variation have opposite signs. The lifted literal walk returns to the same coordinate with the other value. This gives a binary obstruction even without a knot or external arithmetic kernel. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

variable {I : Type} {f : Network I} {x y z : Atom I}
def oppositeSign (a b : Atom I) := a.2 ^^ b.2
inductive Route (f : Network I) (x : Atom I) : Atom I → List Bool → Prop
  | start : Route f x x []
  | step {y z : Atom I} {w : List Bool} (p : Route f x y w) (e : edge f y z) :
      Route f x z (oppositeSign y z :: w)

theorem traced (h : reaches f x y) : ∃ w, Route f x y w := by
  induction h with
  | refl => exact ⟨_,.start⟩
  | tail _ e ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.step w e⟩

def parity : List Bool → Bool
  | [] => false
  | b::w => b ^^ parity w

theorem xor {w} (p : Route f x y w) : parity w=(x.2 ^^ y.2) := by
  induction p with
  | start => simp [parity]
  | @step e v w p _ h =>
    rw [parity,h,oppositeSign]
    exact (by decide : ∀ a b c : Bool, ((b ^^ c) ^^ (a ^^ b))=(a ^^ c)) _ _ _

theorem mod_two (w : List Bool) : (w.count true)%2=(parity w).toNat := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases k : parity w <;> cases b <;> simp [parity,k] at ih ⊢ <;> omega

def compatible (f : Network I) (p : Bits I) :=
  ∀ u v, edge f u v → ((u.2 ^^ p u.1)=(v.2 ^^ p v.1))
theorem transported {p : Bits I} (a : compatible f p) (h : reaches f x y) :
    (x.2 ^^ p x.1)=(y.2 ^^ p y.1) := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (a _ _ e)
theorem obstructed (p : Bits I) (h : negative f) : ¬compatible f p := by
  intro a
  obtain ⟨u,g⟩ := h
  have e := transported a g
  exact (by decide : ∀ x y : Bool, (x ^^ y)≠((!x) ^^ y)) _ _ e

theorem odd [Fintype I] (h : ¬∃ x, f x=x) :
    (∃ v w, Route f v (opp v) w ∧ w.count true%2=1 ∧
      KnotRoundTrip.B2.lifts (parity w) 1 ∧ KnotRoundTrip.B2.lifts (parity w) 3) ∧
      ∀ p, ¬compatible f p := by
  have m := negative_of_no_fixed h
  refine ⟨?_,fun p => obstructed p m⟩
  obtain ⟨v,g⟩ := m
  obtain ⟨w,k⟩ := traced g
  refine ⟨v,w,k,?_⟩
  rw [mod_two,xor k,opp]
  have a : ∀ x : Bool, (x ^^ (!x))=true := by decide
  dsimp only
  rw [a];unfold KnotRoundTrip.B2.lifts;decide

end
end KnotRoundTrip.Next.Feedback
