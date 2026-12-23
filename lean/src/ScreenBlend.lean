import ScreenChart

/-! A small excursion in one more printed coordinate. Its permitted
size can be made arbitrarily small and it vanishes at all four edges
of the parameter square. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

def blend (s : I) (x y : ℝ) := (1-(s:ℝ))*x+(s:ℝ)*y
@[simp] theorem blend0 (x y) : blend 0 x y=x := by simp [blend]
@[simp] theorem blend1 (x y) : blend 1 x y=y := by simp [blend]
@[simp] theorem blend_same (s x) : blend s x x=x := by unfold blend;ring

theorem blend_ok (s : I) {x y : ℝ} (a : in01 x) (b : in01 y) :
    in01 (blend s x y) := by
  have n := sub_nonneg.mpr s.property.2
  exact ⟨add_nonneg (mul_nonneg n a.1) (mul_nonneg s.property.1 b.1),
    (add_le_add (mul_le_mul_of_nonneg_left a.2 n)
      (mul_le_mul_of_nonneg_left b.2 s.property.1)).trans_eq (by ring)⟩

theorem blend_c {T : Type*} [TopologicalSpace T] {a b : T → ℝ} {s : T → I}
    (c : Continuous s) (h : Continuous a) (l : Continuous b) :
    Continuous (fun t => blend (s t) (a t) (b t)) :=
  ((continuous_const.sub (continuous_subtype_val.comp c)).mul h).add
    ((continuous_subtype_val.comp c).mul l)

def mix (s : I) (p q : Space) : Space := fun k => blend s (p k) (q k)
@[simp] theorem mix0 (p q) : mix 0 p q=p := by funext k;exact blend0 _ _
@[simp] theorem mix1 (p q) : mix 1 p q=q := by funext k;exact blend1 _ _
@[simp] theorem mix_same (s p) : mix s p p=p := by funext k;exact blend_same _ _

theorem mix_ok {w : W} (s : I) {p q : Space} (a : block w p) (b : block w q) :
    block w (mix s p q) := by
  obtain ⟨u,d,e,f,g⟩ := a
  obtain ⟨v,l,m,n,r⟩ := b
  refine ⟨fun k => blend_ok s (u k) (v k),?_,?_,?_,fun k x y => ?_⟩
  · rw [mix,d,l,blend_same]
  · rw [mix,e,m,blend_same]
  · rw [mix,f,n,blend_same]
  rw [mix,g _ x y,r _ x y,blend_same]

theorem mix_c {T : Type*} [TopologicalSpace T] {a b : T → Space} {s : T → I}
    (c : Continuous s) (h : Continuous a) (l : Continuous b) :
    Continuous (fun t => mix (s t) (a t) (b t)) :=
  continuous_pi fun k => blend_c c ((continuous_apply k).comp h) ((continuous_apply k).comp l)

def rise (ε : ℝ) (s t : I) := ε*(s:ℝ)*(1-(s:ℝ))*(t:ℝ)*(1-(t:ℝ))
theorem rise_c (ε : ℝ) : Continuous (fun x : I×I => rise ε x.1 x.2) := by
  unfold rise
  fun_prop

theorem rise_range {ε : ℝ} (p : 0 < ε) (s t : I) :
    rise ε s t∈Set.Icc 0 ε := by
  have step {x : ℝ} (u : x∈Set.Icc 0 ε) {y : ℝ} (v : in01 y) :
      x*y∈Set.Icc 0 ε :=
    ⟨mul_nonneg u.1 v.1,(mul_le_of_le_one_right u.1 v.2).trans u.2⟩
  have down (u : I) : in01 (1-(u:ℝ)) :=
    ⟨sub_nonneg.mpr u.property.2,sub_le_self _ u.property.1⟩
  exact step (step (step (step ⟨p.le,le_rfl⟩ s.property) (down s)) t.property) (down t)

theorem rise_boundary {ε : ℝ} (p : 0 < ε) {s t : I} (h : rise ε s t=0) :
    s=0 ∨ s=1 ∨ t=0 ∨ t=1 := by
  simp only [rise,mul_eq_zero,p.ne',false_or,sub_eq_zero] at h
  rcases h with ((h|h)|h)|h
  · exact .inl (Subtype.ext h)
  · exact .inr (.inl (Subtype.ext h.symm))
  · exact .inr (.inr (.inl (Subtype.ext h)))
  exact .inr (.inr (.inr (Subtype.ext h.symm)))

def adjust (j : ℕ) (x : ℝ) (p : Space) : Space := Function.update p j x
theorem adjust_ok {w : W} {j : ℕ} {x : ℝ} {p : Space}
    (a : axis w j) (e : in01 x) (h : block w p) :
    block w (adjust j x p) := by
  have l := a.1
  obtain ⟨u,r,v,t,o⟩ := h
  refine ⟨fun k => ?_,?_,?_,?_,fun k m n => ?_⟩
  · by_cases g : k=j
    · subst k;simpa [adjust] using e
    rw [adjust,Function.update_of_ne g];exact u k
  · rwa [adjust,Function.update_of_ne (by omega : 0≠j)]
  · rwa [adjust,Function.update_of_ne (by omega : 1≠j)]
  · rwa [adjust,Function.update_of_ne (by omega : 3≠j)]
  have ne : k≠j := by rcases a.2 with q|q <;> omega
  rw [adjust,Function.update_of_ne ne];exact o k m n

theorem adjust_c {T : Type*} [TopologicalSpace T] {x : T → ℝ} {p : T → Space}
    (j : ℕ) (c : Continuous x) (h : Continuous p) :
    Continuous (fun t => adjust j (x t) (p t)) := by
  refine continuous_pi fun k => ?_
  by_cases r : k=j
  · subst k;simp only [adjust,Function.update_self];exact c
  simp only [adjust,Function.update_of_ne r]
  exact (continuous_apply k).comp h

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
