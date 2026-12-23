import OwnCubeDecisive

/-! A two-premise implication can use a different Boolean operation
    at each time. Both premises belong to the same preceding layer. -/
namespace CoastlineQ.Own.Cube.Flow

def Rule {ι : Type} (f : ℕ → (ι → Bool) → Bool) (D : ℕ) :=
  ∀ t < D, ∀ a b c : ι → Bool, (∀ i, a i=true ∧ b i=true → c i=true) →
    f t a=true ∧ f t b=true → f (t+1) c=true

end CoastlineQ.Own.Cube.Flow
