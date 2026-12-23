import PivotSwap

/-! The homotopy goes through the equal-weight locus. Every
continuous reversal does so, even if the core coordinates move.
This particular swap cannot be interpreted as a disjoint braid. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Finset
open scoped Classical
noncomputable section
variable {U B E S T W : Finset Bits} {z : Bool → Bits} {p c r : Bits} {b : Bool}
open unitInterval
open scoped ContinuousMap

def ridge (S : Finset Bits) : Set ((↥S → ℝ) × ℝ) :=
  {x | (∀ i, 0≤x.1 i) ∧ 0≤x.2 ∧ (∑ i, x.1 i)+x.2=1 ∧ ((∃ i, x.1 i=0) ∨ x.2=0)}
def diagonal (p : Bits) (S E : Finset Bits) (z : Bool → Bits) : Set (Coords S) :=
  {x | x∈space p S E z ∧ exchange x=x}
def merge (x : Coords S) := (x.1,x.2.1+x.2.2)
def halve (x : (↥S → ℝ) × ℝ) : Coords S := (x.1,x.2/2,x.2/2)

theorem project_ok (g : Strip p B E z S) {x : Coords S} (h : x∈space p S E z) :
    merge x∈ridge S := by
  obtain ⟨⟨a,b,d,k⟩,u⟩ := (geometry g x).mp h
  refine ⟨a,add_nonneg b d,?_,?_⟩
  · simp only [merge];linarith
  rcases u with v|⟨m,n⟩
  · exact .inl v
  exact .inr (by simp [merge,m,n])

private theorem half_nonneg {a : ℝ} (h : 0≤a) : 0≤a/2 := by linarith

theorem split_ok (g : Strip p B E z S) {x : (↥S → ℝ) × ℝ} (h : x∈ridge S) :
    halve x∈diagonal p S E z := by
  obtain ⟨a,b,k,u⟩ := h
  refine ⟨(geometry g _).mpr ⟨⟨a,half_nonneg b,half_nonneg b,?_⟩,?_⟩,rfl⟩
  · simp only [halve];linarith
  rcases u with v|v
  · exact .inl v
  exact .inr (by simp [halve,v])

theorem average (x : Coords S) : halve (merge x)=mix (1/2) x := by
  simp only [halve,merge,mix,Prod.mk.injEq,true_and]
  constructor <;> ring

def fixedRidge (g : Strip p B E z S) : ↥(diagonal p S E z) ≃ₜ ↥(ridge S) where
  toFun x := ⟨merge x.val,project_ok g x.2.1⟩
  invFun x := ⟨halve x.val,split_ok g x.2⟩
  left_inv x := Subtype.ext ((average x.val).trans (fixed_mix x.val x.2.2 _))
  right_inv x := Subtype.ext (Prod.ext rfl (add_halves _))
  continuous_toFun := by unfold merge;fun_prop
  continuous_invFun := by unfold halve;fun_prop

theorem retract (g : Strip p B E z S) :
    ∃ H : I × ↥(space p S E z) → Coords S, Continuous H ∧
      (∀ u, H u∈space p S E z) ∧ (∀ x, H (0,x)=x.val) ∧
      (∀ x, H (1,x)=halve (merge x.val)) ∧ (∀ x, H (1,x)∈diagonal p S E z) ∧
      ∀ x : ↥(space p S E z), x.val∈diagonal p S E z → ∀ t, H (t,x)=x.val := by
  refine ⟨fun u => mix (u.1.val/2) u.2.val,mix_cont.comp
    (((continuous_subtype_val.comp continuous_fst).div_const 2).prodMk
      (continuous_subtype_val.comp continuous_snd)),?_,?_,?_,?_,?_⟩
  · intro u
    exact mix_ok g u.2.2 (half_nonneg u.1.2.1) (by linarith [u.1.2.2])
  · intro x
    change mix (0/2) _=_
    rw [zero_div,mix_start]
  · intro x
    exact (average x.val).symm
  · intro x
    change mix (1/2) _∈_
    rw [←average]
    exact split_ok g (project_ok g x.2)
  exact fun _ e _ => fixed_mix _ e.2 _

theorem collide (f : I → Coords S) (h : Continuous f) (e : f 1=exchange (f 0)) :
    ∃ i, exchange (f i)=f i := by
  let w (t : I) := (f t).2.1-(f t).2.2
  have c : Continuous w := h.snd.fst.sub h.snd.snd
  have k : w 1= -w 0 := by unfold w;rw [e];simp [exchange]
  have z : ∃ i, w i=0 := by
    rcases le_total (w 0) 0 with l|l
    · obtain ⟨i,_,q⟩ := intermediate_value_Icc (show (0:I)≤1 by exact zero_le_one)
        c.continuousOn (show (0:ℝ)∈Set.Icc (w 0) (w 1) from ⟨l,by linarith⟩)
      exact ⟨_,q⟩
    obtain ⟨i,_,q⟩ := intermediate_value_Icc (show (0:I)≤1 by exact zero_le_one)
      c.neg.continuousOn (show (0:ℝ)∈Set.Icc (-w 0) (-w 1) from ⟨by linarith,by linarith⟩)
    change -w i=0 at q
    exact ⟨i,neg_eq_zero.mp q⟩
  obtain ⟨i,v⟩ := z
  have q : (f i).2.1=(f i).2.2 := sub_eq_zero.mp v
  exact ⟨i,Prod.ext rfl (Prod.ext q.symm q)⟩

end
end KnotRoundTrip.Next.Shore.Pivot
