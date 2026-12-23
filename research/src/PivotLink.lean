import PivotFaces

/-! Exact face test in the link of E on the common core and the
two mirrored rows. This is an induced subcomplex of a link. The
two absolute induced homology supports are built separately. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Finset
open scoped Classical
noncomputable section
variable {U B E S T W : Finset Bits} {z : Bool → Bits} {p c r : Bits} {b : Bool}

def caps (z : Bool → Bits) (J : Finset Bool) := J.image z

theorem allowed (g : Strip p B E z S) {J : Finset Bool} (x : T⊆S) :
    fits p ((E ∪ T) ∪ caps z J) ↔ T≠S ∨ J=∅ := by
  constructor
  · intro f
    by_cases h : T=S
    · subst T
      right
      by_contra d
      obtain ⟨b,w⟩ := nonempty_iff_ne_empty.mpr d
      exact g.neither b (Cone.small f (insert_subset
        (mem_union_right _ (mem_image_of_mem _ w)) subset_union_left))
    exact .inl h
  rintro (h|rfl)
  · refine Cone.small (g.removeRow T x h) ?_
    intro i y
    rcases mem_union.mp y with a|b
    · exact mem_insert_of_mem (mem_insert_of_mem a)
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    cases j <;> simp [both]
  simp only [caps,image_empty,union_empty]
  exact Cone.small g.total (union_subset_union (Finset.Subset.refl _) x)

def projection (S : Finset Bits) (v : ↥S → ℝ) :=
  S.attach.filter (fun i => v i≠0) |>.image Subtype.val
theorem project_sub {v : ↥S → ℝ} : projection S v⊆S := by
  intro i y
  obtain ⟨x,_,rfl⟩ := mem_image.mp y
  exact x.2

theorem project (v : ↥S → ℝ) :
    projection S v≠S ↔ ∃ i, v i=0 := by
  constructor
  · intro n
    by_contra! h
    exact n (Finset.Subset.antisymm project_sub (fun i u =>
      mem_image.mpr ⟨⟨i,u⟩,mem_filter.mpr ⟨mem_attach _ _,h _⟩,rfl⟩))
  rintro ⟨i,u⟩ e
  have b : i.val∈projection S v := by rw [e];exact i.2
  obtain ⟨j,d,k⟩ := mem_image.mp b
  exact (mem_filter.mp d).2 ((congrArg v (Subtype.ext k)).trans u)

abbrev Coords (S : Finset Bits) := (↥S → ℝ) × ℝ × ℝ
def endsPresent (x y : ℝ) := (univ : Finset Bool).filter fun b => if b then y≠0 else x≠0
theorem nobody (x y : ℝ) : endsPresent x y=∅ ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    have j (b) : b∉endsPresent x y := by rw [h];simp
    exact ⟨by simpa [endsPresent] using j false,by simpa [endsPresent] using j true⟩
  rintro ⟨rfl,rfl⟩
  simp [endsPresent]

def simplex (x : Coords S) :=
  (∀ i, 0≤x.1 i) ∧ 0≤x.2.1 ∧ 0≤x.2.2 ∧ (∑ i, x.1 i)+x.2.1+x.2.2=1
def space (p : Bits) (S E : Finset Bits) (z : Bool → Bits) : Set (Coords S) :=
  {x | simplex x ∧ fits p ((E ∪ projection S x.1) ∪ caps z (endsPresent x.2.1 x.2.2))}
theorem geometry (g : Strip p B E z S) (x : Coords S) :
    x∈space p S E z ↔ simplex x ∧ ((∃ i, x.1 i=0) ∨ x.2.1=0 ∧ x.2.2=0) := by
  simp only [space,Set.mem_setOf_eq,allowed g project_sub,project,nobody]

end
end KnotRoundTrip.Next.Shore.Pivot
