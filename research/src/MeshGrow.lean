import MeshInverse

/-! Insert a new largest face by adding equal positive mass on it.
The represented vector gains exactly this mass on every coordinate
of the face, independently of the length of the existing chain. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}

variable {b : ℝ}
def add (K : Mesh V) (p : Space) (i : ℕ) (b : ℝ) :=
  Function.update p i (b*(label K i).card)

theorem apart (h : flat K p) {s : Finset V} (u : support (bary K p)⊆s)
    (v : j∈active K p) : label K j⊆s :=
  fun a t => u ((present_all h).mpr ⟨j,v,t⟩)

theorem grew (h : flat K p) (l : i<dim K) (t : support (bary K p)⊆label K i)
    (d : 0≤b) : flat K (add K p i b) := by
  have pos : 0≤b*(label K i).card := mul_nonneg d (Nat.cast_nonneg _)
  have exc (j) (e : j≠i) : add K p i b j=p j := Function.update_of_ne e _ _
  refine ⟨fun j => ?_,fun j r => (exc j (by omega)).trans (h.2.1 j r),?_⟩
  · by_cases v : j=i
    · subst j;rw [add,Function.update_self];exact pos
    rw [exc _ v];exact h.1 _
  intro j a k c g
  have n : ¬comparable K j k := of_decide_eq_true g
  by_cases r : j=i
  · subst j
    have m : k≠i := by intro e;subst k;exact n (.inl (Subset.refl _))
    have u : k∉active K p := fun y => n (.inr (apart h t y))
    exact .inr ((exc _ m).trans (inactive h c u))
  by_cases m : k=i
  · subst k
    have u : j∉active K p := fun y => n (.inl (apart h t y))
    exact .inl ((exc _ r).trans (inactive h a u))
  rw [exc _ m,exc _ r];exact h.2.2 _ a _ c g

theorem installed (h : p i=0) (l : i<dim K) (b : ℝ) (a : V) :
    bary K (add K p i b) a=(if a∈label K i then b else 0)+bary K p a := by
  have t : remove (add K p i b) i=p := by
    rw [remove,add,Function.update_idem,←h,Function.update_eq_self]
  rw [difference _ l,t,part,value,add,Function.update_self,mul_div_cancel_right₀ _ (positive l).ne']

def subtract (x : V → ℝ) (b : ℝ) (a : V) := max 0 (x a-b)
theorem reduces (x : V → ℝ) {b : ℝ} (u : 0≤b) :
    support (subtract x b)⊆support x := by
  intro a m
  rw [present,subtract] at m
  rw [present]
  have h : 0<x a-b := (lt_max_iff.mp m).resolve_left (lt_irrefl _)
  linarith
theorem reduction (x : V → ℝ) {a : V} (l : a∈support x) :
    (support (subtract x (x a))).card<(support x).card := by
  have p : 0<x a := present.mp l
  apply card_lt_card
  exact ⟨reduces x p.le,fun u => by
    have m := u l
    simp [present,subtract] at m⟩

end
end KnotRoundTrip.Next.Subdivision
