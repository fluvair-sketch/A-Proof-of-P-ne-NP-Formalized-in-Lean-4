import RepeatRobust

/-! Express the quantitative implication in the ordinary real
power scale of the readable, enlarged P board. The predictor
may be an arbitrary string and need not be a legal upper ticket. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Repeat
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R V : Bits → Bits} {T W B : Bits → ℕ}

variable {C α : ℝ} {L : ℕ}

def apart (α C : ℝ) (z w y : Bits) := ∃ S : Finset ℕ,
    (S.card:ℝ)≤C*(z.length:ℝ)^α ∧ ∀ i, Assignment.get w i≠Assignment.get y i → i∈S
def accurate (α C : ℝ) (L : ℕ) (R : Bits → Bits) :=
  ∀ z : Bits, L≤z.length → Overall.clean z → Tandem.test z →
    ∃ y, target z false y ∧ apart α C z (R z) y

theorem exponent (h : α<1) : ∃ k : ℕ, α*(k+1:ℕ)≤(k:ℝ) := by
  have l : 0<1-α := by linarith
  obtain ⟨k,v⟩ := exists_nat_gt (1/(1-α))
  have m := (div_lt_iff₀ l).mp v
  refine ⟨k,?_⟩;push_cast;linarith

theorem integer (e : 0<n) (x : (m:ℝ)≤C*(n:ℝ)^α) (h : α*(k+1:ℕ)≤(k:ℝ)) :
    m^(k+1)≤(⌈C⌉₊)^(k+1)*n^k := by
  let D := ⌈C⌉₊
  have q : 1≤(n:ℝ) := by exact_mod_cast e
  have b : (m:ℝ)≤(D:ℝ)*(n:ℝ)^α :=
    x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have u : (m:ℝ)^(k+1)≤(D:ℝ)^(k+1)*(n:ℝ)^k := by
    calc
      _ ≤ ((D:ℝ)*(n:ℝ)^α)^(k+1) := pow_le_pow_left₀ (by positivity) b _
      _ = (D:ℝ)^(k+1)*(n:ℝ)^(α*(k+1:ℕ)) := by
        rw [mul_pow,Real.rpow_mul_natCast (by positivity)]
      _ ≤ (D:ℝ)^(k+1)*(n:ℝ)^(k:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q h) (by positivity)
      _ = _ := by rw [Real.rpow_natCast]
  exact_mod_cast u

theorem necessary (f : R∈FP) (e : α<1) (a : accurate α C L R) : P=NP := by
  obtain ⟨k,p⟩ := exponent e
  refine must (k:=k) (C:=(⌈C⌉₊)^(k+1)) (L:=L+1) f ?_
  intro z l g h
  obtain ⟨y,q,S,b,d⟩ := a z (by omega) g h
  exact ⟨y,q,S,integer (by omega) b p,d⟩

theorem possible_real (q : P=NP) : ∃ R∈FP, ∀ α C, 0≤C → ∀ L, accurate α C L R := by
  obtain ⟨R,v,h⟩ := produce q
  exact ⟨R,v,fun α C _ L z _ p t => ⟨_,h z p t,∅,by simp;positivity,fun i g => (g rfl).elim⟩⟩
theorem exact_power (e : α<1) (p : 0≤C) (L : ℕ) :
    (∃ R∈FP, accurate α C L R) ↔ P=NP := by
  refine ⟨fun ⟨R,f,g⟩ => necessary f e g,fun w => ?_⟩
  obtain ⟨R,h,v⟩ := possible_real w
  exact ⟨R,h,v _ _ p _⟩

theorem far (e : P≠NP) (f : R∈FP) (g : α<1) (C : ℝ) (L : ℕ) :
    ∃ z : Bits, L≤z.length ∧ Overall.clean z ∧ Tandem.test z ∧
      (∃ y, target z false y) ∧ ∀ y, target z false y → ¬apart α C z (R z) y := by
  have bad : ¬accurate α C L R := fun a => e (necessary f g a)
  unfold accurate at bad;push Not at bad
  obtain ⟨z,l,k,p,u⟩ := bad
  exact ⟨z,l,k,p,(present k).mpr p,u⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Repeat
