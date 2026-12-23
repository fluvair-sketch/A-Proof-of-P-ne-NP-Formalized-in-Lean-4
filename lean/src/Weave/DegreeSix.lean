import Weave.SharedFaces

namespace Weave.DegreeSix

open Weave.SharedFaces

/-- Encode zero polynomial by 0, every nonzero polynomial by its degree plus 1.
This keeps the zero polynomial distinct from the constant one. -/
def anfConst (p : Unit → Bool) : Nat := if p () then 1 else 0

/-- Multiplication by a fresh variable raises only a nonzero term's degree. -/
def timesVar : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- One square-free ANF step: write p(x,y) = a(y) XOR (x AND b(y)).
The two restrictions force a = p(0,-), b = p(0,-) XOR p(1,-).
The monomials of a and x*b are disjoint, so their degrees take a maximum. -/
def anfStep {α : Type} (d : (α → Bool) → Nat) (p : Bool × α → Bool) : Nat :=
  max (d (fun y => p (false, y)))
      (timesVar (d (fun y => Bool.xor (p (false, y)) (p (true, y)))))

/-- ANF degree on six bits, with degree zero assigned to both constants. -/
def degree (p : V × V → Bool) : Nat :=
  anfStep (anfStep (anfStep (anfStep (anfStep (anfStep anfConst)))))
    (fun ⟨a, b, c, d, e, f, _⟩ => p ((a, b, c), (d, e, f))) - 1

def nonzero (u : V × V) : Bool :=
  if u = (zero, zero) then false else true

theorem nonzero_degree : degree nonzero = 6 := by rfl

theorem exact_degree (p : V × V → Bool) (h0 : p (zero, zero) = false)
    (h1 : ∀ u, u ≠ (zero, zero) → p u = true) : degree p = 6 := by
  have hp : p = nonzero := by
    funext u
    unfold nonzero
    by_cases hu : u = (zero, zero)
    · rw [if_pos hu, hu, h0]
    · rw [if_neg hu, h1 u hu]
  exact (congrArg degree hp).trans nonzero_degree

theorem lower (p : V × V → Bool) (h0 : p (zero, zero) = false)
    (h1 : ∀ u, u ≠ (zero, zero) → p u = true) : ¬ degree p ≤ 5 := by
  simp [exact_degree p h0 h1]

theorem upper (p : V × V → Bool) (h0 : p (zero, zero) = false)
    (h1 : ∀ u, u ≠ (zero, zero) → p u = true) : degree p ≤ 6 := by
  simp [exact_degree p h0 h1]

end Weave.DegreeSix
