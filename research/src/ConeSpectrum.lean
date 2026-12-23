import ConeAccept

/-! On every legal packet (including arbitrary external words in
the original domain), all induced homology detects exactly the
failure of Q. The whole complex alone always has zero reduced
homology. The proof requires no decider hypothesis. -/
namespace KnotRoundTrip.Next.Shore.Cone
open Complexity Finset
open scoped Classical
noncomputable section
variable {p r x : Bits} {n : ℕ} {S T U : Finset Bits} {F : Family}

theorem small (q : fits p S) (l : T⊆S) : fits p T := by
  obtain ⟨c,b,g⟩ := q
  exact ⟨c,b,fun r h => g _ (l h)⟩

theorem flat (q : fits p S) (n : ℕ) : ¬Shore.H p S n := by
  rintro ⟨F,live,f,u,v⟩
  obtain ⟨y,b⟩ := live
  obtain ⟨l,t,_⟩ := f _ b
  obtain ⟨x,e⟩ := card_pos.mp (show 0<y.card by omega)
  refine v (cone x F) ?_ (contraction (l e) f u)
  intro U h
  obtain ⟨A,a,rfl⟩ := mem_image.mp h
  obtain ⟨g,j⟩ := mem_filter.mp a
  have w := insert_subset (l e) (f _ g).1
  exact ⟨w,by rw [card_insert_of_notMem j,(f _ g).2.1],small q w⟩

/-- General form of the wall argument of ShoreHomology. The
numerical size estimate on a late self packet is unnecessary. -/
theorem on_minimal (h : ∀ T⊆S, fits p T ↔ T≠S) (l : 2≤S.card) : H p S (S.card-2) := by
  refine ⟨wall S,face_size (card_pos.mp (by omega)),?_,?_,?_⟩
  · intro T t
    obtain ⟨r,k,rfl⟩ := mem_image.mp t
    have n : S.erase r≠S := fun e => notMem_erase r S (by rw [e];exact k)
    exact ⟨erase_subset _ _,by rw [card_erase_of_mem k];omega,(h _ (erase_subset _ _)).mpr n⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro T t
    obtain ⟨a,b,c⟩ := mem_filter.mp t
    rw [incidence (mem_powerset.mp a)] at c;omega
  intro G g f
  have e : G=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T t
    obtain ⟨u,v,q⟩ := g T t
    exact (h T u).mp q (Finset.eq_of_subset_of_card_le u (by omega))
  have a := face_size (show S.Nonempty from card_pos.mp (by omega))
  have z : modTwo S (S.card-2+1) G=∅ := by rw [e];simp [modTwo]
  exact a.ne_empty (f.symm.trans z)

def subset (p : Bits) (S : Finset Bits) := ∀ r∈S, r.length=Shore.width p
def detects (p : Bits) := ∃ S, subset p S ∧ Shore.H p S (S.card-2)

theorem solved (v : p∈Q) (l : subset p S) : fits p S := by
  obtain ⟨_,c,b,g⟩ := (original p).mp v
  refine ⟨c,b,?_⟩
  intro r t
  exact ((applies p c r).mp (g r (l r t))).2

theorem criterion (d : p∈dom) : detects p ↔ p∉Q := by
  constructor
  · rintro ⟨S,l,k⟩ y
    exact flat (solved y l) _ k
  intro y
  obtain ⟨T,eq⟩ := Shore.universal (Shore.width p)
  let bad := T.powerset.filter fun s => ¬fits p s
  have a : T∈bad := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),
    no_joint (T:=T) d y eq⟩
  obtain ⟨S,t,min⟩ := exists_min_image bad Finset.card ⟨T,a⟩
  obtain ⟨e,z⟩ := mem_filter.mp t
  have v := mem_powerset.mp e
  have b : 2≤S.card := by
    by_contra! q
    rcases S.eq_empty_or_nonempty with rfl|⟨x,h⟩
    · exact z ⟨[],Nat.zero_le _,by simp [holds]⟩
    have l : S⊆{x} := fun r m => mem_singleton.mpr
      (card_le_one.mp (show S.card≤1 by omega) _ m _ h)
    exact z (small (singleton d x) l)
  refine ⟨S,fun r h => (eq r).mp (v h),on_minimal ?_ b⟩
  intro U s
  refine ⟨fun f g => z (g ▸ f),fun n => ?_⟩
  by_contra f
  exact n (eq_of_subset_of_card_le s (min U
    (mem_filter.mpr ⟨mem_powerset.mpr (s.trans v),f⟩)))

theorem exact (p : Bits) :
    (p∈Q ↔ p∈dom ∧ ∀ S, subset p S → ∀ n, ¬Shore.H p S n) ∧
    (∀ n, ¬Shore.H p (allRows p) n) := by
  refine ⟨⟨fun h => ?_,?_⟩,whole p⟩
  · exact ⟨((original _).mp h).1,fun _ l => flat (solved h l)⟩
  rintro ⟨d,s⟩
  by_contra e
  obtain ⟨S,t,v⟩ := (criterion d).mpr e
  exact s S t _ v

end
end KnotRoundTrip.Next.Shore.Cone
