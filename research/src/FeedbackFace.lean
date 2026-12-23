import FeedbackFlip

/-! Maximize the number of pinned literals in a nonempty face mapped to itself. If the Boolean map has no fixed point, a free coordinate remains and both of its output values occur on this face. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

variable {I : Type} {S T : Finset (Atom I)} {x y : Bits I}
variable {i : I} {f : Network I} {u v : Atom I}

def agrees (S : Finset (Atom I)) (x : Bits I) := ∀ a∈S, x a.1=a.2
def stable (f : Network I) (S : Finset (Atom I)) :=
  (∃ x, agrees S x) ∧ ∀ x, agrees S x → agrees S (f x)
def free (S : Finset (Atom I)) (i : I) := ∀ b, (i,b)∉S
def full (f : Network I) (S : Finset (Atom I)) :=
  stable f S ∧ ∀ T, stable f T → T.card≤S.card

theorem fixed_part (a : agrees S x) (b : agrees S y) (h : x i≠y i) :
    free S i := fun p g => h ((a (i,p) g).trans (b (i,p) g).symm)
theorem avoids (p : u∈S) : ¬free S u.1 :=
  fun h => h u.2 p

theorem maximum [Fintype I] (f : Network I) : ∃ S, full f S := by
  let L := (Finset.univ : Finset (Atom I)).powerset.filter (stable f)
  have mem (T) : T∈L ↔ stable f T := by simp [L]
  have root : ∅∈L := (mem _).mpr ⟨⟨fun _ => false,by simp [agrees]⟩,by simp [agrees]⟩
  obtain ⟨S,s,h⟩ := Finset.exists_max_image L Finset.card ⟨_,root⟩
  exact ⟨S,(mem S).mp s,fun T g => h _ ((mem T).mpr g)⟩

theorem excludes (g : full f S) (l : S⊆T) (p : u∈T) (n : u∉S) : ¬stable f T := by
  intro v
  have b := Finset.eq_of_subset_of_card_le l (g.2 T v)
  exact n (b.symm ▸ p)
theorem unpinned (g : stable f S) (d : ¬∃ x, f x=x) : ∃ i, free S i := by
  obtain ⟨x,t⟩ := g.1
  by_contra! no
  exact d ⟨x,funext (fun i => Classical.byContradiction
    fun v => no i (fixed_part (g.2 x t) t v))⟩

theorem flexible (g : full f S) (v : free S i) (b : Bool) :
    ∃ x, agrees S x ∧ f x i=b := by
  by_contra! fail
  have fixed (x) (l : agrees S x) : f x i=(!b) :=
    (by decide : ∀ a b : Bool, a≠b → a=(!b)) _ _ (fail x l)
  let E := insert (i,!b) S
  have k (y) (a : agrees S y) (s : y i=(!b)) : agrees E y := by
    intro p h
    rcases Finset.mem_insert.mp h with rfl|q
    · exact s
    exact a p q
  obtain ⟨x,t⟩ := g.1.1
  have y := g.1.2 x t
  have d : S⊆E := Finset.subset_insert .. 
  refine excludes g d (Finset.mem_insert_self ..) (v (!b)) ⟨⟨_,k _ y (fixed x t)⟩,?_⟩
  intro z s
  have h : agrees S z := fun _ p => s _ (d p)
  exact k _ (g.1.2 _ h) (fixed z h)

end
end KnotRoundTrip.Next.Feedback
