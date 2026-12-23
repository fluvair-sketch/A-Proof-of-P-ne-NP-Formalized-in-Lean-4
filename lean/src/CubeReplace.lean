import CubeAliases

/-! Moving one redundant representative in an inclusion-minimal
obstruction. A face is always evaluated with a single common code. -/
namespace KnotRoundTrip.Next.Saturation.Aliases
open FinalWeave.Cube Feedback.Native
open scoped Classical
noncomputable section
variable {p c x y z : W} {T D S : Finset W}

theorem subface (u : S⊆D) (f : fits p D) : fits p S := by
  obtain ⟨c,l,g⟩ := f
  exact ⟨c,l,fun y h => g y (Finset.mem_toList.mpr (u (Finset.mem_toList.mp h)))⟩

theorem not_both (g : Core p T) (e : eqRow p x y) (u : x∈T) (v : y∈T) : x=y := by
  by_contra different
  obtain ⟨c,small,pass⟩ := g.face _ (Finset.erase_ssubset u)
  apply g.whole
  refine ⟨c,small,fun w mem => ?_⟩
  by_cases d : w=x
  · subst w
    exact (e.2 c).mp (pass y (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨Ne.symm different,v⟩)))
  exact pass w (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨d,Finset.mem_toList.mp mem⟩))

theorem transport (e : eqRow p x y) (S : Finset W) (c : W) :
    agrees p c (insert x S : Finset W).toList ↔ agrees p c (insert y S : Finset W).toList := by
  simp only [agrees,Finset.mem_toList,Finset.forall_mem_insert,e.2 c]

theorem remap (e : eqRow p x y) (S : Finset W) :
    fits p (insert x S) ↔ fits p (insert y S) :=
  exists_congr (transport e S)

theorem change (g : Core p T) (u : x∈T) (e : eqRow p x y) :
    y∉T.erase x ∧ Core p (insert y (T.erase x)) := by
  have off : y∉T.erase x := fun h =>
    (Finset.mem_erase.mp h).1 (not_both g e u (Finset.mem_erase.mp h).2).symm
  refine ⟨off,?_,?_,?_⟩
  · intro z h
    rcases Finset.mem_insert.mp h with rfl|w
    · exact e.1.trans (g.typed _ u)
    exact g.typed _ (Finset.mem_erase.mp w).2
  · rw [←remap e,Finset.insert_erase u]
    exact g.whole
  · intro S pr
    by_cases v : y∈S
    · have sub : S.erase y ⊆ T.erase x := by
        intro z h
        obtain ⟨a,b⟩ := Finset.mem_erase.mp h
        exact (Finset.mem_insert.mp (pr.1 b)).resolve_left a
      have less : insert x (S.erase y) ⊂ T := by
        refine ⟨Finset.insert_subset u (sub.trans (Finset.erase_subset _ _)),fun h => pr.2 ?_⟩
        intro z m
        rcases Finset.mem_insert.mp m with rfl|w
        · exact v
        have i := Finset.mem_erase.mp w
        exact (Finset.mem_erase.mp ((Finset.mem_insert.mp (h i.2)).resolve_left i.1)).2
      rw [←Finset.insert_erase v,←remap e]
      exact g.face _ less
    refine subface ?_ (g.face _ (Finset.erase_ssubset u))
    intro z m
    exact (Finset.mem_insert.mp (pr.1 m)).resolve_left (fun o => v (o ▸ m))

theorem family (g : Core p T) (u : x∈T) (a : init p x) :
    ∃ H : Finset (Finset W), H.card=2^(5*clock p) ∧
      ∀ V∈H, Core p V ∧ V.card=T.card ∧
        (∃ y, eqRow p x y ∧ V=insert y (T.erase x)) ∧
        ∀ c, agrees p c T.toList ↔ agrees p c V.toList := by
  obtain ⟨A,size,all⟩ := group a
  let f := fun y => insert y (T.erase x)
  have inj : Set.InjOn f ↑A := by
    intro y h z k d
    have mem : y∈f z := d ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp mem).resolve_right (change g u (all _ h)).1
  refine ⟨A.image f,by rw [Finset.card_image_of_injOn inj,size],fun V v => ?_⟩
  obtain ⟨y,t,rfl⟩ := Finset.mem_image.mp v
  obtain ⟨off,new⟩ := change g u (all _ t)
  refine ⟨new,?_,⟨y,all _ t,rfl⟩,fun c => ?_⟩
  · rw [show f y=insert y (T.erase x) from rfl,Finset.card_insert_of_notMem off,
      Finset.card_erase_add_one u]
  simpa only [Finset.insert_erase u] using transport (all _ t) (T.erase x) c

end
end KnotRoundTrip.Next.Saturation.Aliases
