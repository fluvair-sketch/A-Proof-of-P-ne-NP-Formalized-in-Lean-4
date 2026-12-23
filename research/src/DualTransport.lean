import PositiveTest

/-! # Transport under refinement of finite observations

When `W` determines `V` on the sample, every test of `V` is a test of `W`.
Only the sample is finite; neither label type needs to be inhabited.
-/

namespace DualTransport

variable {I Y Z : Type} [Fintype I]

omit [Fintype I] in
private theorem pullback {A : Type} [Zero A] (W : I → Y) (V : I → Z)
    (h : ∀ i j, W i = W j → V i = V j) (d : Z → A) :
    ∃ g : Y → A, ∀ i, g (W i) = d (V i) := by
  classical
  refine ⟨fun y => if e : ∃ j, W j = y then d (V e.choose) else 0, ?_⟩
  intro i
  have e : ∃ j, W j = W i := ⟨i, rfl⟩
  simpa only [dite_eq_left e] using congrArg d (h e.choose i e.choose_spec)

/-- The loss reduction is exactly the squared change in fitted values. -/
theorem loss_exact (W : I → Y) (V : I → Z)
    (h : ∀ i j, W i = W j → V i = V j) (f : I → ℚ) :
    Pooled.loss V f = Pooled.loss W f + ∑ i, (Pooled.fit W f i - Pooled.fit V f i)^2 := by
  obtain ⟨g, hg⟩ := pullback W V h (Pooled.mean V f)
  simpa only [Pooled.loss, Pooled.fit, hg] using Pooled.sum_sq_sub W f g

/-- Refinement cannot increase the fitted loss. -/
theorem loss_mono (W : I → Y) (V : I → Z)
    (h : ∀ i j, W i = W j → V i = V j) (f : I → ℚ) :
    Pooled.loss W f ≤ Pooled.loss V f := by
  rw [loss_exact W V h f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Every integer row annihilating all `W` tests also annihilates all `V` tests. -/
theorem carries (W : I → Y) (V : I → Z)
    (h : ∀ i j, W i = W j → V i = V j) (a : I → ℤ)
    (ann : ∀ d : Y → ℤ, ∑ i, a i * d (W i) = 0) :
    ∀ d : Z → ℤ, ∑ i, a i * d (V i) = 0 := by
  intro d
  obtain ⟨g, hg⟩ := pullback W V h d
  simpa only [hg] using ann g

/-- The two-point rows `eᵢ - eⱼ` already detect every failure of refinement. -/
theorem refinement_of_carries (W : I → Y) (V : I → Z)
    (hc : ∀ a : I → ℤ, (∀ d : Y → ℤ, ∑ i, a i * d (W i) = 0) →
      ∀ d : Z → ℤ, ∑ i, a i * d (V i) = 0) :
    ∀ i j, W i = W j → V i = V j := by
  classical
  intro i j hw
  let a : I → ℤ := fun k => (if i = k then 1 else 0) - (if j = k then 1 else 0)
  have eval (u : I → ℤ) : (∑ k, a k * u k) = u i - u j := by
    simp [a, sub_mul, ite_mul, Finset.sum_sub_distrib]
  have ann : ∀ d : Y → ℤ, ∑ k, a k * d (W k) = 0 := by
    intro d
    rw [eval (fun k => d (W k)), hw, sub_self]
  by_contra hne
  let d : Z → ℤ := fun z => if V i = z then 1 else 0
  have hz := hc a ann d
  rw [eval (fun k => d (V k))] at hz
  simp [d, hne] at hz

end DualTransport
