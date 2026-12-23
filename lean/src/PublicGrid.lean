import ContextLaw

/-! # Why a copied public input cannot be a quantum measuring apparatus

A fixed family of P-computable cell values is jointly constant in a
sufficiently small neighborhood of every profile in the completion.
No condition of noncommunication or memory erasure is imposed on P.
-/
namespace PublicGrid
open PNP LivePairs LiveFork OnePoint MagicGrid ForkCover GermSquare FixedTests
open scoped Classical
noncomputable section

def Visible (X : Query → Grid) := ∀ i j, ∃ L ∈ Complexity.P,
  ∀ q, packed q ∈ L ↔ X q i j = true

theorem level {X : Query → Grid} (vis : Visible X) :
    ∃ k, ∀ q p, view k q = view k p → X q = X p := by
  have one (a : Idx × Idx) : ∃ k, ∀ q p, view k q = view k p → X q a.1 a.2 = X p a.1 a.2 := by
    obtain ⟨L,hL,read⟩ := vis a.1 a.2
    obtain ⟨k,cap⟩ := (test_iff _).mp hL
    refine ⟨k,fun q p e => Bool.eq_iff_iff.mpr ?_⟩
    exact (read q).symm.trans ((decide_eq_decide.mp (cap.constant_on_types e)).trans (read p))
  choose k hk using one
  refine ⟨Finset.univ.sup k,fun q p e => ?_⟩
  funext i j
  exact hk (i,j) q p (lower (Finset.le_sup (f:=k) (Finset.mem_univ _)) e)

/-- A single distribution over complete classical records always provides
a global value in the support sense. This lemma only needs one real record. -/
theorem direct (S : Set Query) (X : Query → Grid) (ne : S.Nonempty) :
    sectionOf (fun c t => ∃ q ∈ S, see (X q) c = t) := by
  obtain ⟨q,h⟩ := ne
  exact ⟨X q,fun _ => ⟨q,h,rfl⟩⟩

/-- Local correctness of a public response on each of the six questions.
Even the neighborhoods can initially depend on the line. -/
def responsive (z : Point) (X : Query → Grid) :=
  ∀ c, ∃ k, ∀ q ∈ cell z k, active q → permits q c (see (X q) c)

theorem near_iff (z : Point) :
    (∃ X, Visible X ∧ responsive z X) ↔ sectionOf (germ z) := by
  constructor
  · rintro ⟨X,vis,answers⟩
    obtain ⟨k,fix⟩ := level vis
    by_cases atK : (cell z k).Nonempty
    · obtain ⟨p,hp⟩ := atK
      refine ⟨X p,fun c => ?_⟩
      obtain ⟨j,covers⟩ := answers c
      refine ⟨max k j,?_⟩
      intro q hq a
      have e : view k q = view k p := (entry_eq _ _ _).mp
        ((hq k (le_max_left _ _)).trans (hp k le_rfl).symm)
      rw [← fix q p e]
      exact covers q (fun i le => hq i (le.trans (le_max_right _ _))) a
    · exact ⟨template false,fun _ => ⟨k,fun q hq _ => (atK ⟨q,hq⟩).elim⟩⟩
  · rintro ⟨G,h⟩
    refine ⟨fun _ => G,?_,?_⟩
    · intro i j
      exact ⟨{_w | G i j = true},Complexity.FPPred.mem_P (Complexity.FPPred.const _),fun _ => Iff.rfl⟩
    · exact h

theorem barrier (z : Point) : Switch z ↔ ¬ ∃ X, Visible X ∧ responsive z X := by
  rw [near_iff,point_iff,Branches.local_iff]

/-- At a genuine switch, one PARTICULAR context fails arbitrarily near the
point for every given public grid. Context may depend on the grid, not k. -/
theorem single_test {z : Point} (sw : Switch z) (X : Query → Grid) (vis : Visible X) :
    ∃ c, ∀ k, ∃ q ∈ cell z k, active q ∧ ¬ permits q c (see (X q) c) := by
  by_contra no
  apply (barrier z).mp sw
  refine ⟨X,vis,?_⟩
  intro c
  by_contra miss
  apply no
  refine ⟨c,fun k => ?_⟩
  by_contra none
  exact miss ⟨k,fun q hq a => Classical.byContradiction fun fail => none ⟨q,hq,a,fail⟩⟩
end
end PublicGrid
