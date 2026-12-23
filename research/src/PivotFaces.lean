import PivotStrip

/-! Extract an absolute minimal nonface for each orientation.
The two supports share their entire large core. Only the selected
target and at most three fixed checks can differ. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Finset
open scoped Classical
noncomputable section
variable {U B E S T W : Finset Bits} {z : Bool → Bits} {p c r : Bits} {b : Bool}

theorem find_core (a : all_fit p) (l : Cone.subset p U) (n : ¬fits p U) :
    ∃ W⊆U, Obstruction p W := by
  let D := U.powerset.filter fun T => ¬fits p T
  have h : U∈D := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),n⟩
  obtain ⟨W,q,m⟩ := exists_min_image D Finset.card ⟨_,h⟩
  obtain ⟨v,u⟩ := mem_filter.mp q
  have k := mem_powerset.mp v
  refine ⟨W,k,fun i h => l i (k h),lt_of_not_ge (fun l => u (a W l)),
    fun s l => ⟨fun h a => u (a ▸ h),fun a => ?_⟩⟩
  by_contra e
  exact a (eq_of_subset_of_card_le l
    (m s (mem_filter.mpr ⟨mem_powerset.mpr (l.trans k),e⟩)))

def core (p : Bits) (S E : Finset Bits) (x : Bits) (W : Finset Bits) :=
  Obstruction p W ∧ x∈W ∧ S⊆W ∧ W⊆insert x (E ∪ S) ∧ H p W (W.card-2)

theorem near (f : Linked p B E z) (g : Strip p B E z S) (a : all_fit p)
    (e : 1024≤p.length) (l : Cone.subset p B) (u : ∀ b, (z b).length=Shore.width p) (b : Bool) :
    ∃ W, core p S E (z b) W := by
  have k : E ∪ S ⊆ B := union_subset f.base (g.inside.trans sdiff_subset)
  have h : Cone.subset p (insert (z b) (E ∪ S)) := by
    intro i v
    rcases mem_insert.mp v with rfl|j
    · exact u _
    exact l i (k j)
  obtain ⟨W,j,q⟩ := find_core a h (g.neither b)
  have v : ¬fits p W := fun t => (q.missing _ (Finset.Subset.refl _)).mp t rfl
  have s : z b∈W := by
    by_contra n
    exact v (Cone.small g.total (Cone.strip j n))
  have y : S⊆W := by
    intro x t
    by_contra w
    obtain ⟨c,d,h,_⟩ := attack g t
    refine v ⟨c,d,fun i mem => h _ ?_⟩
    rcases mem_insert.mp (j mem) with eq|m
    · rw [eq]
      cases b <;> simp [both]
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    rcases mem_union.mp m with o|r
    · exact mem_union_left _ o
    exact mem_union_right _ (mem_erase.mpr ⟨fun eq => w (eq ▸ mem),r⟩)
  have d := Nat.le_sqrt.mpr (show 32*32≤p.length from e)
  have t := Nat.mul_le_mul e d
  have c := q.size
  unfold Coast.Native.limit at c
  exact ⟨W,q,s,y,j,class_of_minimal q (by omega)⟩

theorem large (f : Linked p B E z) (g : Strip p B E z S) (a : all_fit p) :
    Coast.Native.limit p.length≤S.card+3 := by
  have q := g.neither false
  have u := (card_insert_le (z false) (E ∪ S)).trans (Nat.succ_le_succ (card_union_le _ _))
  have v := f.short
  by_contra! t
  exact q (a _ (by omega))

theorem separate_supports {V : Finset Bits} (f : Linked p B E z) (g : Strip p B E z S)
    (u : core p S E (z false) W) (v : core p S E (z true) V) :
    S⊆W ∩ V ∧ W≠V ∧ W \ V ⊆ insert (z false) E ∧ V \ W ⊆ insert (z true) E := by
  have k : E ∪ S ⊆ B := union_subset f.base (g.inside.trans sdiff_subset)
  refine ⟨subset_inter u.2.2.1 v.2.2.1,?_,?_,?_⟩
  · intro e
    have x : z false∈V := e ▸ u.2.1
    rcases mem_insert.mp (v.2.2.2.1 x) with x|x
    · exact Bool.false_ne_true (f.separate x)
    exact f.fresh _ (k x)
  · intro i y
    obtain ⟨a,b⟩ := mem_sdiff.mp y
    rcases mem_insert.mp (u.2.2.2.1 a) with x|x
    · exact mem_insert.mpr (.inl x)
    exact mem_insert_of_mem ((mem_union.mp x).resolve_right fun d => b (v.2.2.1 d))
  intro i y
  obtain ⟨a,b⟩ := mem_sdiff.mp y
  rcases mem_insert.mp (v.2.2.2.1 a) with x|x
  · exact mem_insert.mpr (.inl x)
  exact mem_insert_of_mem ((mem_union.mp x).resolve_right fun d => b (u.2.2.1 d))

end
end KnotRoundTrip.Next.Shore.Pivot
