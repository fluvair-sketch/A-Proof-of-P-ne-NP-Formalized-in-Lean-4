import ConeChain

/-! Absolute vs induced homology on the ORIGINAL row set. A
literal chain contraction over F₂. This never changes the truth
of a single row, the program or the length of any witness. -/
namespace KnotRoundTrip.Next.Shore.Cone
open Complexity Finset
open scoped Classical
noncomputable section
variable {p r x : Bits} {n : ℕ} {S T U : Finset Bits} {F : Family}

theorem add (a : x∈T) (h : respected p S n F) (t : T.card=n) :
    (over (cone x F) T).card+(if T∈F then 1 else 0)=(over F (T.erase x)).card := by
  rw [incident a,←through a h t,Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not _

theorem contraction (a : x∈S) (h : respected p S (n+1) F) (cycle : modTwo S n F=∅) :
    modTwo S (n+1) (cone x F)=F := by
  ext T
  rw [modTwo,mem_filter,mem_powerset]
  change T⊆S ∧ T.card=n+1 ∧ (over (cone x F) T).card%2=1 ↔ T∈F
  by_cases pos : T⊆S ∧ T.card=n+1
  · obtain ⟨u,t⟩ := pos
    rw [and_iff_right u,and_iff_right t]
    by_cases e : x∈T
    · have even : (over F (T.erase x)).card%2≠1 := by
        intro w
        have m : T.erase x∈modTwo S n F := mem_filter.mpr
          ⟨mem_powerset.mpr ((erase_subset _ _).trans u),by rw [card_erase_of_mem e,t];omega,w⟩
        rw [cycle] at m;contradiction
      have z := add e h t
      by_cases g : T∈F
      · rw [ite_eq_left g] at z
        exact iff_of_true (by omega) g
      rw [ite_eq_right g] at z
      exact iff_of_false (by omega) g
    rw [base_count e h t]
    by_cases q : T∈F <;> simp [q]
  exact iff_of_false (fun g => pos ⟨g.1,g.2.1⟩)
    (fun t => pos ⟨(h T t).1,(h T t).2.1⟩)

theorem vanish (a : x∈S) (v : silent p x) (n : ℕ) : ¬Shore.H p S n := by
  rintro ⟨F,_,f,u,z⟩
  exact z _ (raises a v f) (contraction a f u)
theorem whole (p : Bits) (n : ℕ) : ¬Shore.H p (allRows p) n :=
  vanish (apex p).1 (apex p).2 n

theorem distinction (h : Obstruction p S) (l : 2≤S.card) :
    tip p∉S ∧ Shore.H p S (S.card-2) ∧
    (∀ n, ¬Shore.H p (insert (tip p) S) n) ∧
    (∀ n, ¬Shore.H p (allRows p) n) ∧ ¬fits p (insert (tip p) S) := by
  have e := apex p
  refine ⟨missing h e.2,class_of_minimal h l,vanish (mem_insert_self _ _) e.2,whole p,?_⟩
  rintro ⟨c,v,k⟩
  exact (h.missing S (Finset.Subset.refl _)).mp
    ⟨c,v,fun r g => k _ (mem_insert_of_mem g)⟩ rfl

end
end KnotRoundTrip.Next.Shore.Cone
