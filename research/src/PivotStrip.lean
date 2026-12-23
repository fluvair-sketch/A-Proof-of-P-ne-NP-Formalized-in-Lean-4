import PivotPinned

/-! A minimal part of the old prefix in the link of the three
fixed checks. When even one support row is removed, a single raw
word clears both target orders simultaneously. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Finset
open scoped Classical
noncomputable section
variable {U B E S T W : Finset Bits} {z : Bool → Bits} {p c r : Bits} {b : Bool}

def both (z : Bool → Bits) (U : Finset Bits) := insert (z false) (insert (z true) U)

theorem joint (f : Linked p B E z) (s : E⊆T) (b : Bool) :
    fits p (insert (z b) T) ↔ fits p (both z T) := by
  constructor
  · rintro ⟨c,l,x⟩
    have ok := x (z b) (mem_insert_self _ _)
    have t : holds p c T := fun _ u => x _ (mem_insert_of_mem u)
    have g := f.eq c (fun _ u => t _ (s u))
    refine ⟨c,l,fun i u => ?_⟩
    rcases mem_insert.mp u with rfl|h
    · exact (g _ _).mp ok
    rcases mem_insert.mp h with rfl|v
    · exact (g _ _).mp ok
    exact t _ v
  intro x
  apply Cone.small x
  cases b <;> simp [both]

structure Strip (p : Bits) (B E : Finset Bits) (z : Bool → Bits) (S : Finset Bits) : Prop where
  inside : S⊆B \ E
  total : fits p (E ∪ S)
  neither : ∀ b, ¬fits p (insert (z b) (E ∪ S))
  removeRow : ∀ T⊆S, T≠S → fits p (both z (E ∪ T))

theorem thin (f : Linked p B E z) :
    ∃ S, Strip p B E z S := by
  let W := B \ E
  let bad := W.powerset.filter fun T => ¬fits p (both z (E ∪ T))
  have u : W∈bad := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),?_⟩
    rintro ⟨c,l,h⟩
    have g : holds p c B := by
      intro i v
      apply h
      have x : i∈E ∪ W := by
        by_cases t : i∈E
        · exact mem_union_left _ t
        exact mem_union_right _ (mem_sdiff.mpr ⟨v,t⟩)
      exact mem_insert_of_mem (mem_insert_of_mem x)
    exact f.fail c l g false (h _ (mem_insert_self _ _))
  obtain ⟨S,m,g⟩ := exists_min_image bad Finset.card ⟨_,u⟩
  obtain ⟨v,e⟩ := mem_filter.mp m
  have l := mem_powerset.mp v
  refine ⟨S,l,Cone.small f.yes (union_subset f.base (l.trans sdiff_subset)),
    fun b t => e ((joint f subset_union_left b).mp t),?_⟩
  intro T h q
  by_contra n
  exact q (eq_of_subset_of_card_le h
    (g T (mem_filter.mpr ⟨mem_powerset.mpr (h.trans l),n⟩)))

theorem attack (g : Strip p B E z S) (x : r∈S) :
    ∃ c : Bits, c.length≤p.length^3 ∧ holds p c (both z (E ∪ S.erase r)) ∧
      rawTest p c r≠[true] := by
  obtain ⟨c,u,h⟩ := g.removeRow _ (erase_subset r S)
    (fun e => notMem_erase r S (by rw [e];exact x))
  refine ⟨c,u,h,fun ok => g.neither false ⟨c,u,fun j a => ?_⟩⟩
  rcases mem_insert.mp a with rfl|m
  · exact h _ (mem_insert_self _ _)
  by_cases e : j=r
  · exact e.symm ▸ ok
  apply h
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  rcases mem_union.mp m with d|s
  · exact mem_union_left _ d
  exact mem_union_right _ (mem_erase.mpr ⟨e,s⟩)

end
end KnotRoundTrip.Next.Shore.Pivot
