import CubeHeadCore

/-! Enlarge an induced obstruction by every equivalent naming of one
marked test. The old cycle survives in the union because its opposite
facet has no admissible coface, even in the larger vertex set. -/
namespace KnotRoundTrip.Next.Saturation.Lift
open FinalWeave.Cube Aliases Feedback.Native
open scoped Classical
noncomputable section
variable {p x : W} {T U D : Finset W}

theorem agrees_iff (v : p∈Shore.dom) (S : Finset W) :
    fits p S ↔ Shore.fits p S := by
  unfold fits Shore.fits
  refine exists_congr fun c => and_congr_right fun _ => ?_
  exact ⟨fun h a k => ((Shore.applies ..).mp (h a (Finset.mem_toList.mpr k))).2,
    fun h a k => (Shore.applies ..).mpr ⟨v,h a (Finset.mem_toList.mp k)⟩⟩

def sealed (p : W) (U D : Finset W) :=
  ∀ y∈U, y∉D → ¬fits p (insert y D)

theorem sealed_class (g : Core p T) (k : x∈T)
    (rule : ∀ y∈U, y∉T → eqRow p x y) :
    sealed p U (T.erase x) := by
  intro y m no
  by_cases old : y∈T
  · have e : y=x := Classical.byContradiction fun l => no (Finset.mem_erase.mpr ⟨l,old⟩)
    rw [e,Finset.insert_erase k]
    exact g.whole
  exact (Aliases.change g k (rule y m old)).2.whole

theorem wall_cycle (_inc : T⊆U) (l : 2≤T.card) :
    Shore.modTwo U (T.card-2) (Shore.wall T)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A a
  obtain ⟨_,sz,odd⟩ := Finset.mem_filter.mp a
  have sub : A ⊆ T := by
    have big : 0<((Shore.wall T).filter (fun B => A⊆B)).card := by omega
    obtain ⟨B,h⟩ := Finset.card_pos.mp big
    obtain ⟨v,z⟩ := Finset.mem_filter.mp h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp v
    exact z.trans (Finset.erase_subset ..)
  rw [Shore.incidence sub] at odd
  omega

theorem not_filled (v : p∈Shore.dom) (closedFace : sealed p U D)
    (c : ℕ) (size : D.card<c) (G : Shore.Family) (valid : Shore.respected p U c G) :
    D ∉ Shore.modTwo U D.card G := by
  intro hit
  have odd := (Finset.mem_filter.mp hit).2.2
  have nz (m : ℕ) (par : m%2=1) : 0<m := by omega
  have pos := nz _ odd
  obtain ⟨s,u⟩ := Finset.card_pos.mp pos
  obtain ⟨w,k⟩ := Finset.mem_filter.mp u
  obtain ⟨a,b,h⟩ := valid s w
  obtain ⟨y,ys,miss⟩ := Finset.not_subset.mp (show ¬s⊆D by
    intro h
    exact size.not_ge (b.symm.trans_le (Finset.card_le_card h)))
  exact closedFace y (a ys) miss (subface (Finset.insert_subset ys k) ((agrees_iff v s).mpr h))

theorem survives (v : p∈Shore.dom) (g : Core p T) (k : x∈T)
    (l : 2≤T.card) (inc : T⊆U) (closedFace : sealed p U (T.erase x)) :
    Shore.H p U (T.card-2) := by
  refine ⟨Shore.wall T,Shore.face_size ⟨x,k⟩,?_,wall_cycle inc l,?_⟩
  · intro s h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.erase_subset ..).trans inc,by rw [Finset.card_erase_of_mem m];omega,
      (agrees_iff v _).mp (g.face _ (Finset.erase_ssubset m))⟩
  intro G all eq
  have len : (T.erase x).card=T.card-2+1 := by rw [Finset.card_erase_of_mem k];omega
  have bad := not_filled v closedFace (T.card-2+2) (by omega) G all
  rw [len,eq] at bad
  exact bad (Finset.mem_image_of_mem _ k)

theorem extended (v : p∈Shore.dom) (g : Core p T) (k : x∈T)
    (l : 2≤T.card) (inc : T⊆U) (rule : ∀ y∈U, y∉T → eqRow p x y) :
    Shore.H p U (T.card-2) := survives v g k l inc (sealed_class g k rule)

end
end KnotRoundTrip.Next.Saturation.Lift

