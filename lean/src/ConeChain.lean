import ConeRows

/-! An explicit chain contraction with coefficients in F₂ on the
whole row complex. Every face containing the chosen apex is
omitted before coning. -/
namespace KnotRoundTrip.Next.Shore.Cone
open Complexity Finset
open scoped Classical
noncomputable section
variable {p r x : Bits} {n : ℕ} {S T U : Finset Bits} {F : Family}

def cone (x : Bits) (F : Family) := (F.filter fun U => x∉U).image (insert x)
def over (F : Family) (T : Finset Bits) := F.filter (fun U => T⊆U)
theorem raises (a : x∈S) (z : silent p x) (h : respected p S n F) :
    respected p S (n+1) (cone x F) := by
  intro T t
  obtain ⟨U,u,rfl⟩ := mem_image.mp t
  obtain ⟨v,w⟩ := mem_filter.mp u
  obtain ⟨s,k,b⟩ := h U v
  exact ⟨insert_subset a s,by rw [card_insert_of_notMem w,k],insert_tip z b⟩

theorem strip (t : T⊆insert x U) (g : x∉T) : T⊆U := by
  intro j u
  rcases mem_insert.mp (t u) with rfl|w
  · exact (g u).elim
  exact w

theorem base_count (g : x∉T) (h : respected p S n F) (t : T.card=n) :
    (over (cone x F) T).card=if T∈F then 1 else 0 := by
  have e : over (cone x F) T=if T∈F then {insert x T} else ∅ := by
    ext V
    have a : V∈over (cone x F) T ↔ T∈F ∧ V=insert x T := by
      constructor
      · intro v
        obtain ⟨k,l⟩ := mem_filter.mp v
        obtain ⟨U,u,rfl⟩ := mem_image.mp k
        have s := (mem_filter.mp u).1
        have eq : T=U := eq_of_subset_of_card_le (strip l g) (by rw [(h U s).2.1,t])
        rw [eq];exact ⟨s,rfl⟩
      rintro ⟨q,rfl⟩
      exact mem_filter.mpr ⟨mem_image.mpr ⟨T,mem_filter.mpr ⟨q,g⟩,rfl⟩,
        subset_insert _ _⟩
    rw [a];split <;> simp_all only [mem_singleton,notMem_empty,
      true_and,false_and,iff_self]
  rw [e];split <;> simp_all

theorem incident (t : x∈T) :
    (over (cone x F) T).card=((over F (T.erase x)).filter (fun A => x∉A)).card := by
  have e : over (cone x F) T =
      ((over F (T.erase x)).filter (fun A => x∉A)).image (insert x) := by
    ext V
    constructor
    · intro h
      obtain ⟨k,v⟩ := mem_filter.mp h
      obtain ⟨U,p,rfl⟩ := mem_image.mp k
      obtain ⟨a,b⟩ := mem_filter.mp p
      exact mem_image.mpr ⟨U,mem_filter.mpr ⟨mem_filter.mpr
        ⟨a,strip ((erase_subset _ _).trans v) (notMem_erase _ _)⟩,b⟩,rfl⟩
    intro h
    obtain ⟨U,g,rfl⟩ := mem_image.mp h
    obtain ⟨m,q⟩ := mem_filter.mp g
    obtain ⟨a,b⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨mem_image.mpr ⟨U,mem_filter.mpr ⟨a,q⟩,rfl⟩,?_⟩
    have l := insert_subset_insert (a:=x) b
    rw [insert_erase t] at l;exact l
  rw [e,card_image_iff.mpr]
  intro A a B b f
  have y := congrArg (fun S : Finset Bits => S.erase x) f
  simpa only [erase_insert (mem_filter.mp a).2,erase_insert (mem_filter.mp b).2] using y
theorem through (a : x∈T) (h : respected p S n F) (t : T.card=n) :
    ((over F (T.erase x)).filter (fun A => x∈A)).card=if T∈F then 1 else 0 := by
  have e : ((over F (T.erase x)).filter (fun A => x∈A))=if T∈F then {T} else ∅ := by
    ext U
    have u : U∈((over F (T.erase x)).filter (fun A => x∈A)) ↔ T∈F ∧ U=T := by
      constructor
      · intro q
        obtain ⟨v,w⟩ := mem_filter.mp q
        obtain ⟨b,d⟩ := mem_filter.mp v
        have l : T⊆U := by
          have m := insert_subset w d
          rw [insert_erase a] at m;exact m
        have eq := eq_of_subset_of_card_le l (by rw [(h U b).2.1,t])
        rw [eq];exact ⟨b,rfl⟩
      rintro ⟨r,rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,erase_subset _ _⟩,a⟩
    rw [u];split <;> simp_all only [mem_singleton,notMem_empty,
      true_and,false_and,iff_self]
  rw [e];split <;> simp_all

end
end KnotRoundTrip.Next.Shore.Cone
