import DynamicEndpoint

/-!
# The parity obstruction at a twisted seal

`x i a` is the bit on the edge from column `i` to column `i+1` in transported
lane `a`. The two equations in column `i` share the rung bit `r i`.
-/

namespace TwistSeal

abbrev Rail := Bool → Bool

def flux (x : Rail) := x false ^^ x true

def charge (i : ℤ) (a : Bool) := decide (i = 0) && a

def law (x : ℤ → Rail) (r : ℤ → Bool) (i : ℤ) (a : Bool) : Prop :=
  ((x (i - 1) a ^^ x i a) ^^ r i) = charge i a

private theorem cancel_rung (u v w z b : Bool) :
    (w ^^ z) = ((u ^^ v) ^^ (((u ^^ w) ^^ b) ^^ ((v ^^ z) ^^ b))) := by
  cases u <;> cases v <;> cases w <;> cases z <;> cases b <;> rfl

/-- The common rung cancels, leaving a change of flux only at the root. -/
theorem flux_step {x : ℤ → Rail} {r : ℤ → Bool} {i : ℤ}
    (h : ∀ a, law x r i a) :
    flux (x i) = (flux (x (i - 1)) ^^ decide (i = 0)) := by
  have hf := h false
  have ht := h true
  unfold law at hf ht
  have e := cancel_rung (x (i - 1) false) (x (i - 1) true) (x i false) (x i true) (r i)
  rw [hf, ht] at e
  simpa [flux, charge] using e

private theorem flux_off_root {x : ℤ → Rail} {r : ℤ → Bool} {i : ℤ}
    (h : ∀ a, law x r i a) (hi : i ≠ 0) :
    flux (x i) = flux (x (i - 1)) := by
  simpa [hi] using flux_step h

/-- The output and input cuts of every centered interval have opposite flux. -/
theorem jump {x r} {n : ℕ}
    (h : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) → ∀ a : Bool, law x r i a) :
    flux (x (n : ℤ)) ≠ flux (x (-(n : ℤ) - 1)) := by
  induction n with
  | zero =>
      change flux (x 0) ≠ flux (x (0 - 1))
      have e := flux_step (h 0 (by omega) (by omega))
      rw [e]
      cases flux (x (0 - 1)) <;> decide
  | succ n ih =>
      have right := flux_off_root (h (n.succ : ℤ) (by omega) (by omega)) (by omega)
      have left := flux_off_root (h (-(n.succ : ℤ)) (by omega) (by omega)) (by omega)
      rw [right, ← left, show (n.succ : ℤ) - 1 = (n : ℤ) by omega,
        show -(n.succ : ℤ) = -(n : ℤ) - 1 by omega]
      exact ih (fun i lo hi => h i (by omega) (by omega))

theorem flux_swap (x : Rail) : flux (fun a => x (!a)) = flux x := by
  change (x true ^^ x false) = (x false ^^ x true)
  cases x false <;> cases x true <;> rfl

theorem flux_complement (x : Rail) : flux (fun a => !(x a)) = flux x := by
  change ((!x false) ^^ (!x true)) = (x false ^^ x true)
  cases x false <;> cases x true <;> rfl

/-- A swap alone identifies the two ends of each edge without changing its bit. -/
theorem twisted {x r} {n : ℕ}
    (h : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) → ∀ a : Bool, law x r i a)
    (cap : ∀ a, x n a = x (-(n : ℤ) - 1) (!a)) : False := by
  apply jump h
  calc
    flux (x n) = flux (fun a => x (-(n : ℤ) - 1) (!a)) := congrArg flux (funext cap)
    _ = _ := flux_swap _

theorem flux_signed (x flip : Rail) :
    flux (fun a => x (!a) ^^ flip a) = (flux x ^^ flux flip) := by
  change ((x true ^^ flip false) ^^ (x false ^^ flip true)) =
    ((x false ^^ x true) ^^ (flip false ^^ flip true))
  cases x false <;> cases x true <;> cases flip false <;> cases flip true <;> rfl

theorem flux_eq_true_iff (flip : Rail) :
    flux flip = true ↔ (flip false = true ∧ flip true = false) ∨
      (flip false = false ∧ flip true = true) := by
  unfold flux
  cases flip false <;> cases flip true <;> decide

/-- A sign is a change of the same-edge equality rule, not a relabeling:
precisely the signed lanes give different bits at the two ends. -/
theorem signed_mismatch {x : ℤ → Rail} {n : ℕ} {flip : Rail}
    (cap : ∀ a, x n a = (x (-(n : ℤ) - 1) (!a) ^^ flip a)) (a : Bool) :
    x n a ≠ x (-(n : ℤ) - 1) (!a) ↔ flip a = true := by
  rw [cap a]
  cases x (-(n : ℤ) - 1) (!a) <;> cases flip a <;> decide

/-- An explicit witness: the incoming cut is zero and the outgoing cut is `flip`. -/
def stepRail (flip : Rail) (i : ℤ) : Rail := fun a => if i < 0 then false else flip a

theorem step_law {flip : Rail} (hf : flux flip = true) (i : ℤ) (a : Bool) :
    law (stepRail flip) (fun j => charge j (flip false)) i a := by
  by_cases hi : i = 0
  · subst i
    cases a with
    | false => simp [law, stepRail, charge]
    | true =>
        have e : (flip true ^^ flip false) = true := (flux_swap flip).trans hf
        simpa [law, stepRail, charge] using e
  · by_cases hn : i < 0
    · simp [law, stepRail, charge, hi, hn, show i - 1 < 0 by omega]
    · simp [law, stepRail, charge, hi, hn, show ¬ i - 1 < 0 by omega]

/-- For every radius, solvability of the signed seal is equivalent to flipping
exactly one lane. No sign and two signs both leave the obstruction intact. -/
theorem signed_iff (n : ℕ) (flip : Rail) :
    (∃ x : ℤ → Rail, ∃ r : ℤ → Bool,
      (∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) → ∀ a : Bool, law x r i a) ∧
      (∀ a, x n a = (x (-(n : ℤ) - 1) (!a) ^^ flip a))) ↔ flux flip = true := by
  constructor
  · rintro ⟨x, r, h, cap⟩
    have e : flux (x n) = (flux (x (-(n : ℤ) - 1)) ^^ flux flip) := by
      calc
        flux (x n) = flux (fun a => x (-(n : ℤ) - 1) (!a) ^^ flip a) :=
          congrArg flux (funext cap)
        _ = _ := flux_signed _ _
    cases hf : flux flip with
    | false => exact False.elim (jump h (by simpa [hf] using e))
    | true => rfl
  · intro hf
    refine ⟨stepRail flip, fun j => charge j (flip false), fun i _ _ => step_law hf i, ?_⟩
    intro a
    simp [stepRail, show -(n : ℤ) - 1 < 0 by omega]

/-- Radius zero is a single column, not a nondegenerate ladder. Its two
root equations also determine the rung once the incoming bits are given. -/
theorem signed_zero_iff {x : ℤ → Rail} {r : ℤ → Bool} {flip : Rail}
    (cap : ∀ a, x 0 a = (x (-1) (!a) ^^ flip a)) :
    (∀ a, law x r 0 a) ↔ flux flip = true ∧ r 0 = (flux (x (-1)) ^^ flip false) := by
  have two : (∀ a, law x r 0 a) ↔ law x r 0 false ∧ law x r 0 true := by
    constructor
    · exact fun h => ⟨h false, h true⟩
    · rintro ⟨hf, ht⟩ a
      cases a with
      | false => exact hf
      | true => exact ht
  have cf : x 0 false = (x (-1) true ^^ flip false) := cap false
  have ct : x 0 true = (x (-1) false ^^ flip true) := cap true
  rw [two]
  change (((x (-1) false ^^ x 0 false) ^^ r 0) = false ∧
    ((x (-1) true ^^ x 0 true) ^^ r 0) = true) ↔ _
  rw [cf, ct]
  unfold flux
  cases x (-1) false <;> cases x (-1) true <;> cases flip false <;>
    cases flip true <;> cases r 0 <;> decide

end TwistSeal
