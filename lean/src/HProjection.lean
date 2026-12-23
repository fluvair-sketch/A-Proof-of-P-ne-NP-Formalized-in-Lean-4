import HWords
namespace KnotRoundTrip.Next.Universal.Hide
open Frame (joins)
open KnotRoundTrip.Next.Universal.Small (Tuple data flux F fixes Test)
open Switch (reference after)
open scoped Classical
noncomputable section
variable {I : Type} (n : ℕ) (f : ℕ → I) (l h : I → Bool) (s : Bool) (u : Tuple I)

theorem unroll :
    (∀ j, word n f l h s u j=1) ↔ hit n f l h s u := by
  constructor
  · intro a
    refine ⟨⟨fun j => ?_,fun i => ⟨fun t j => ?_,fun t j => ?_⟩⟩,fun i t => ?_⟩
    · have e := a (.inl j)
      rw [init,Small.result,Small.trivial] at e
      exact e
    · have e := a (.inr (i,j))
      rwa [frozen _ _ _ _ _ _ t,Small.trivial] at e
    · by_cases y : j=.inr i
      · subst j;exact Frame.self _
      have e := a (.inr (i,j))
      rwa [other _ _ _ _ _ _ t y,Small.trivial] at e
    have e := a (.inr (i,.inr i))
    rwa [openAt _ _ _ _ _ _ t] at e
  rintro ⟨a,b⟩ (j|⟨i,j⟩)
  · rw [init,Small.result,Small.trivial];exact a.1 _
  by_cases t : reserved n f i
  · rw [frozen _ _ _ _ _ _ t,Small.trivial]
    exact (a.2 i).1 t j
  by_cases y : j=.inr i
  · subst j;rw [openAt _ _ _ _ _ _ t];exact b _ t
  rw [other _ _ _ _ _ _ t y,Small.trivial]
  exact (a.2 i).2 t j

theorem wL (v : Small.Shade) (g : S) :
    ((fixes (Small.commutator (flux v) g)).card:F)=
    if Small.commutator (flux v) g=1 then 1 else 0 := by
  rw [Small.left]
  simp only [Small.trivial]
theorem wR (g : S) (v : Small.Shade) :
    ((fixes (Small.commutator g (flux v))).card:F)=
    if Small.commutator g (flux v)=1 then 1 else 0 := by
  rw [Small.right]
  simp only [Small.trivial]

theorem cost (j : Test I) :
    ((fixes (word n f l h s u j)).card:F)=if word n f l h s u j=1 then 1 else 0 := by
  rcases j with j|⟨i,j⟩
  · rw [init,Small.local_value]
    simp only [Small.result,Small.trivial]
  by_cases p : reserved n f i
  · rw [frozen _ _ _ _ _ _ p];exact wR _ (u j)
  by_cases z : j=.inr i
  · subst j;rw [openAt _ _ _ _ _ _ p,read,test]
    exact wR _ (after s u (.inl 2))
  rw [other _ _ _ _ _ _ p z]
  exact wL (u (.inr i)) _

theorem product [Fintype I] (a : zeros n f l h) :
    (∏ j, ((fixes (word n f l h s u j)).card:F))=Small.productWeight (Switch.desired s l h) u := by
  simp_rw [cost]
  rw [Fintype.prod_boole,Small.filter]
  simp only [unroll,equivalent _ _ _ _ _ a]

end
end KnotRoundTrip.Next.Universal.Hide
