import FeedbackFace

/-! No fixed point entails a negative closed dependency walk. Choose a free literal with the fewest free ancestors. If their signs were consistent, those ancestors could all be pinned on the same stable face, contradicting maximality. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {f : Network I} {x y : Bits I}
variable {S : Finset (Atom I)} {u v : Atom I}

def cone (f : Network I) (S : Finset (Atom I)) (v : Atom I) :=
  Finset.univ.filter (fun u => free S u.1 ∧ reaches f u v)
theorem inside : u∈cone f S v ↔ free S u.1 ∧ reaches f u v := by simp [cone]
theorem root (f : Network I) (d : free S v.1) : v∈cone f S v :=
  inside.mpr ⟨d,Relation.ReflTransGen.refl⟩
theorem shrinks (p : u∈cone f S v) : cone f S u⊆cone f S v := by
  intro t e
  obtain ⟨a,k⟩ := inside.mp e
  exact inside.mpr ⟨a,Relation.ReflTransGen.trans k (inside.mp p).2⟩

theorem pin (g : full f S) (v : Atom I)
    (a : agrees S x) (t : agrees (cone f S v) x) :
    agrees (cone f S v) (f x) := by
  intro u h
  obtain ⟨b,d⟩ := inside.mp h
  obtain ⟨y,c,l⟩ := flexible g b u.2
  by_contra n
  have r : f y u.1≠f x u.1 := fun eq => n (eq.symm.trans l)
  obtain ⟨i,e,k⟩ := source r
  rw [l] at k
  have i0 := fixed_part c a e
  have prev : reaches f (i,y i) u := Relation.ReflTransGen.single k
  have mem : (i,y i)∈cone f S v := inside.mpr ⟨i0,Relation.ReflTransGen.trans prev d⟩
  exact e (t _ mem).symm

theorem collision (g : full f S) (v : Atom I) (d : free S v.1) :
    ∃ u∈cone f S v, opp u∈cone f S v := by
  by_contra! consistent
  obtain ⟨x,a⟩ := g.1.1
  let y := fun i => if free S i then decide ((i,true)∈cone f S v) else x i
  have b : agrees S y := by
    intro u k
    dsimp only [y]; rw [ite_eq_right (avoids k)]
    exact a _ k
  have c : agrees (cone f S v) y := by
    rintro ⟨i,l⟩ h
    have q : free S i := (inside.mp h).1
    change y i=l
    rw [show y i=decide ((i,true)∈cone f S v) from ite_eq_left q]
    cases l
    · exact decide_eq_false (consistent _ h)
    exact decide_eq_true h
  let T := S ∪ cone f S v
  have sub : S⊆T := Finset.subset_union_left
  have extra : cone f S v⊆T := Finset.subset_union_right
  have all (z : Bits I) (p : agrees S z) (r : agrees (cone f S v) z) :
      agrees T z := by
    intro i k
    exact (Finset.mem_union.mp k).elim (p i) (r i)
  refine excludes g sub (extra (root f d)) (d v.2) ⟨⟨y,all y b c⟩,?_⟩
  intro z h
  have h₁ : agrees S z := fun _ w => h _ (sub w)
  exact all _ (g.1.2 _ h₁) (pin g v h₁ (fun _ u => h _ (extra u)))

theorem negative_of_no_fixed (h : ¬∃ x, f x=x) : negative f := by
  obtain ⟨S,g⟩ := maximum f
  obtain ⟨i,a⟩ := unpinned g.1 h
  let L := (Finset.univ : Finset (Atom I)).filter (fun u => free S u.1)
  have l (u : Atom I) : u∈L ↔ free S u.1 := by simp [L]
  have e : L.Nonempty := ⟨(i,false),(l _).mpr a⟩
  obtain ⟨v,q,r⟩ := Finset.exists_min_image L (fun z => (cone f S z).card) e
  have d := (l v).mp q
  obtain ⟨p,k,t⟩ := collision g v d
  have b := (l _).mpr (inside.mp t).1
  have eq := Finset.eq_of_subset_of_card_le (shrinks t) (r _ b)
  have back : v∈cone f S (opp p) := by rw [eq];exact root _ d
  exact ⟨p,Relation.ReflTransGen.trans (inside.mp k).2 (inside.mp back).2⟩
theorem fixed_of_balanced (h : ¬negative f) : ∃ x, f x=x :=
  Classical.byContradiction fun n => h (negative_of_no_fixed n)

end
end KnotRoundTrip.Next.Feedback
