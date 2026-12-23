import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real

/-! The continuous one-dimensional analogue. The object tested is a
nowhere-zero section (a signed displacement), not the existence of a
fibre or of the centre line. Even approximate closure has an obstruction. -/
namespace FiberLine
open Set

theorem either_end_or_inside {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) :
    (∃ t ∈ Icc (0:ℝ) 1, f t = 0) ∨
      ((0 < f 0 ∧ 0 < f 1) ∨ (f 0 < 0 ∧ f 1 < 0)) := by
  rcases le_total (f 0) 0 with a|a <;> rcases le_total (f 1) 0 with b|b
  · rcases a.eq_or_lt with z|u
    · exact Or.inl ⟨0,left_mem_Icc.mpr zero_le_one,z⟩
    rcases b.eq_or_lt with z|v
    · exact Or.inl ⟨1,right_mem_Icc.mpr zero_le_one,z⟩
    exact Or.inr (Or.inr ⟨u,v⟩)
  · exact Or.inl (intermediate_value_Icc zero_le_one hc ⟨a,b⟩)
  · exact Or.inl (intermediate_value_Icc' zero_le_one hc ⟨b,a⟩)
  · rcases a.eq_or_lt with z|u
    · exact Or.inl ⟨0,left_mem_Icc.mpr zero_le_one,z.symm⟩
    rcases b.eq_or_lt with z|v
    · exact Or.inl ⟨1,right_mem_Icc.mpr zero_le_one,z.symm⟩
    exact Or.inr (Or.inl ⟨u,v⟩)

/-- If the strand never meets zero, the gap at the reversed seam
is exactly the sum of the absolute displacements at its ends. -/
theorem magnitude {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (clear : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0) :
    |f 1+f 0| = |f 1|+|f 0| := by
  rcases either_end_or_inside hc with ⟨t,h,z⟩ | (⟨a,b⟩|⟨a,b⟩)
  · exact (clear t h z).elim
  · rw [abs_of_pos (add_pos b a),abs_of_pos a,abs_of_pos b]
  · rw [abs_of_neg (add_neg b a),abs_of_neg a,abs_of_neg b,neg_add]

theorem forced {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) (sewn : f 1 = -f 0) :
    ∃ t ∈ Icc (0:ℝ) 1, f t=0 := by
  rcases either_end_or_inside hc with h|⟨a,b⟩|⟨a,b⟩
  · exact h
  · rw [sewn] at b
    exact (not_lt_of_ge (neg_nonpos.mpr a.le) b).elim
  · rw [sewn] at b
    exact (not_lt_of_ge (neg_nonneg.mpr a.le) b).elim

theorem margin {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    {δ : ℝ} (pos : 0 < δ) (safe : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ |f t|) :
    δ+δ ≤ |f 1+f 0| := by
  have clear (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : f t ≠ 0 := by
    have gt := pos.trans_le (safe t h)
    intro z; rw [z,abs_zero] at gt
    exact (lt_irrefl _ gt)
  rw [magnitude hc clear]
  exact add_le_add (safe _ (right_mem_Icc.mpr zero_le_one)) (safe _ (left_mem_Icc.mpr zero_le_one))

/-- The two rails can rotate together in dimension two. This path has
opposite endpoints and never vanishes. -/
def bypass (t : ℝ) := ((1-t)-t,t*(1-t))

theorem second_coordinate :
    Continuous bypass ∧ bypass 1 = -bypass 0 ∧ ∀ t : ℝ, bypass t ≠ 0 := by
  have g : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
  refine ⟨(g.sub continuous_id).prodMk (continuous_id.mul g),?_,?_⟩
  · ext <;> simp [bypass]
  · intro t eq
    have v : t*(1-t) = 0 := congrArg Prod.snd eq
    have u : (1-t)-t = 0 := congrArg Prod.fst eq
    rcases mul_eq_zero.mp v with h | h
    · rw [h] at u;simp at u
    · have e := sub_eq_zero.mp h
      rw [← e] at u;simp at u

end FiberLine
#print axioms FiberLine.forced
#print axioms FiberLine.margin
#print axioms FiberLine.second_coordinate
