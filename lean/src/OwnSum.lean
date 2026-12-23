import OwnDecoder

/-! Equality of the low n bits after addition. At every level two
outputs for the upper part are shared, one for each carry. Complementing
the second operand uses the same construction for a signed difference.
All targets and offsets are compile-time naturals of arbitrary size. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C : RawCircuit} {f g : X → ℕ} {w n : ℕ}

namespace CarryPair

private def low (flip : Bool) (b : ℕ) := if flip then 1 - b % 2 else b % 2
private def total (flip : Bool) (n a b : ℕ) :=
  a % 2^n + if flip then 2^n - 1 - b % 2^n else b % 2^n

private theorem split_total (flip : Bool) (n a b : ℕ) :
    total flip (n+1) a b = 2 * total flip n (a/2) (b/2) + a%2 + low flip b := by
  have := Nat.mod_lt (b/2) (Nat.two_pow_pos n)
  cases flip <;> simp [total, low, pow_succ', Nat.mod_mul] <;> omega

private theorem low_calc (b : Field S C (w+1) g) (flip : Bool) :
    Calc S C 1 (fun x => low flip (g x) = 1) := by
  apply (choose (b.reads 0 (Nat.succ_pos _)) (!flip)).adjust le_rfl
  intro x
  cases flip <;> simp [low, Digit]
  omega

/-- With the two higher-bit outputs already available, one digit costs
at most 22 new gates in total, including both carry choices. -/
private theorem digit {p q A B : X → ℕ} (u : ℕ)
    (hp : ∀ x, p x ≤ 1) (hq : ∀ x, q x ≤ 1)
    (split : ∀ x, B x = 2*A x + p x + q x)
    (lo : Calc S C 1 (fun x => p x = 1)) (hi : Calc S C 1 (fun x => q x = 1))
    (h : Has S C (fun x => A x = u/2)) (k : Has S C (fun x => A x + 1 = u/2))
    (wf : C.TopologicallyWellFormed S.w) :
    ∃ E, More S C E 22 ∧ Has S E (fun x => B x = u) ∧ Has S E (fun x => B x + 1 = u) := by
  have even : Calc S C 11 (fun x => B x = 2*(u/2)) := by
    apply ((h.calc.and (lo.neg.and hi.neg)).or (k.calc.and (lo.and hi))).adjust le_rfl
    intro x
    have := hp x
    have := hq x
    rw [split]
    omega
  have odd : Calc S C 9 (fun x => p x + q x = 1) := by
    apply ((lo.and hi.neg).or (lo.neg.and hi)).adjust le_rfl
    intro x
    have := hp x
    have := hq x
    omega
  have zero : Calc S C 11 (fun x => B x = u) := by
    by_cases parity : u%2 = 0
    · apply even.adjust le_rfl
      intro x
      omega
    apply (h.calc.and odd).adjust (by decide)
    intro x
    rw [split]
    have := hp x
    have := hq x
    omega
  have one : Calc S C 11 (fun x => B x + 1 = u) := by
    by_cases parity : u%2 = 0
    · apply (k.calc.and odd).adjust (by decide)
      intro x
      rw [split]
      have := hp x
      have := hq x
      omega
    apply even.adjust le_rfl
    intro x
    omega
  obtain ⟨D,d,r⟩ := zero.make wf
  obtain ⟨E,e,s⟩ := one D _ d
  exact ⟨E,d.trans e,e.keep r,s⟩

private theorem pair (a : Field S C w f) (b : Field S C w g) (h : n ≤ w)
    (flip : Bool) (u : ℕ) (wf : C.TopologicallyWellFormed S.w) :
    ∃ D, More S C D (22*n+2) ∧
      Has S D (fun x => total flip n (f x) (g x) = u) ∧
      Has S D (fun x => total flip n (f x) (g x) + 1 = u) := by
  induction n generalizing w f g u with
  | zero =>
    obtain ⟨D,d,r⟩ := (constant S C (0 = u)).make wf
    obtain ⟨E,e,s⟩ := constant S C (1 = u) D _ d
    refine ⟨E,d.trans e,(e.keep r).change ?_,s.change ?_⟩ <;> simp [total, Nat.mod_one]
  | succ n ih =>
    cases w with
    | zero => omega
    | succ w =>
      obtain ⟨D,d,r,s⟩ := ih a.half b.half (Nat.le_of_succ_le_succ h) (u/2)
      have l : Calc S D 1 (fun x => f x % 2 = 1) := by
        apply (d.keep (a.reads 0 (Nat.succ_pos _))).calc.adjust (by decide)
        simp [Digit]
      have m := low_calc (b.keep d) flip
      obtain ⟨E,e,t,z⟩ := digit (A := fun x => total flip n (f x/2) (g x/2))
        (B := fun x => total flip (n+1) (f x) (g x)) u
        (fun x => by omega) (fun x => by cases flip <;> simp [low] <;> omega)
        (fun x => split_total _ _ _ _) l m r s d.top
      exact ⟨E,(d.trans e).le (by omega),t,z⟩

private theorem compare_bits (a : Field S C w f) (b : Field S C w g) (h : n ≤ w)
    (flip : Bool) (u : ℕ) :
    Calc S C (22*n+2) (fun x => total flip n (f x) (g x) = u) := by
  intro D k e
  obtain ⟨E,d,r,_⟩ := pair (a.keep e) (b.keep e) h flip u e.top
  exact ⟨E,d,r⟩

end CarryPair

open CarryPair in
theorem sum_eq (a : Field S C w f) (b : Field S C w g) (h : n ≤ w) (u : ℕ) :
    Calc S C (128*(n+1)) (fun x => f x % 2^n + g x % 2^n = u) := by
  exact (compare_bits a b h false u).raise (by omega)

open CarryPair in
theorem shift_eq (a : Field S C w f) (b : Field S C w g) (h : n ≤ w) (u v : ℕ) :
    Calc S C (128*(n+1)) (fun x => f x % 2^n + u = g x % 2^n + v) := by
  by_cases bound : u ≤ 2^n - 1 + v
  · apply (compare_bits a b h true (2^n - 1 + v - u)).adjust (by omega)
    intro x
    have := Nat.mod_lt (g x) (Nat.two_pow_pos n)
    change f x % 2^n + (2^n - 1 - g x % 2^n) = 2^n - 1 + v - u ↔ _
    omega
  apply (constant S C False).adjust (by omega)
  intro x
  have := Nat.mod_lt (g x) (Nat.two_pow_pos n)
  exact ⟨False.elim, fun e => by omega⟩

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.sum_eq
#print axioms CoastlineQ.Own.Bus.shift_eq
