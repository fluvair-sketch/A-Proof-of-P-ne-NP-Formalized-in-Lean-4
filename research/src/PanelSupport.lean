import PanelReturn

/-! Returning along the normalized flags cannot turn a zero coordinate on. At least one flag stays exactly one. These two facts justify the deformation in the whole physical space. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
open unitInterval
open scoped ContinuousMap
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}
    {p q : Space n m} {v : Triple} {j : Lane}

theorem reduced {r : ℝ} (d : r≤4) (w : level s r (normalize p) j≠0) :
    p (flag j)≠0 ∧ enabled s j := by
  obtain ⟨h,b⟩ := enter w
  exact ⟨fun a => b (absent d (zero_flag a)),h⟩
theorem core_support (k : p∈body L H e s) (i : Fin 11)
    (f : p (bit i)=0) : base s (normalize p) i=0 := by
  have h (j : Lane) (g : p (arm j)=0) : wave 1 (normalize p) j=0 := by
    apply absent (by norm_num)
    apply zero_flag
    by_contra t
    have a := (inspect k).1.1 j t
    exact zero_ne_one (g.symm.trans a)
  have q (j : Lane) (g : p (flag j)=0) : wave 0 (normalize p) j=0 :=
    absent (by norm_num) (zero_flag g)
  fin_cases i
  · exact k.2.1.1.symm.trans f
  · exact h 0 f
  · exact h 1 f
  · rfl
  · rfl
  · exact h 2 f
  · exact k.2.1.2.1.symm.trans f
  · change level s 2 (normalize p) 2=0
    by_contra t
    obtain ⟨r,w⟩ := reduced (by norm_num) t
    exact zero_ne_one (f.symm.trans (up k r w).1)
  · exact q 0 f
  · exact q 1 f
  · exact q 2 f

theorem smaller (h : p∈body L H e s) : respects p (fill L e s (normalize p)) := by
  rintro (i|i|⟨k,j,r⟩) g
  · by_contra t
    obtain ⟨a,eq,b⟩ := data_src t
    subst i
    obtain ⟨v,w⟩ := reduced le_rfl b
    exact zero_ne_one (g.symm.trans (up h v w).2.2)
  · exact core_support h _ g
  fin_cases k
  · exact (h.2.1.2.2.1 _ _).symm.trans g
  · exact (h.2.1.2.2.2 _ _).symm.trans g
  change fill L e s (normalize p) (via j r)=0
  rw [via_eq]
  split
  next d =>
    by_contra t
    obtain ⟨v,w⟩ := reduced (by norm_num) t
    have b := (up h v w).2.1
    rw [d] at b
    exact zero_ne_one (g.symm.trans b)
  rfl

theorem stationary (h : p∈body L H e s) :
    ∃ j, p (flag j)=1 ∧ fill L e s (normalize p) (flag j)=1 := by
  obtain ⟨j,x⟩ := (inspect h).2.2
  exact ⟨j,x,(flag_eq _ _ _ _ _).trans (first (boundary h x))⟩

theorem preserves (y : D (H e && s)) (j : Lane) (h : y.val j=0) :
    normalize (fill L e s y.val) j=0 := by
  apply zero_flag
  rw [flag_eq,absent (by norm_num : (0:ℝ)≤4) h]

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
