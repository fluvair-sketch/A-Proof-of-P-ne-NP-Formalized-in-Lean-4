import Difficulty

/-! # Logging: no antagonism between two already public P computations

A fixed pair of machines can be run together and both outputs retained,
along with the original input. A fresh postcondition on the outputs is
a different task from performing the two computations.
-/
namespace Archive
open PNP Complexity FixedTests LivePairs
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

def logBoth (f g : Word → Word) (w : Word) := pair w (pair (f w) (g w))

theorem copy {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    logBoth f g ∈ FP ∧ ∀ w,
      pairFst (logBoth f g w) = w ∧ pairFst (pairSnd (logBoth f g w)) = f w ∧
      pairSnd (pairSnd (logBoth f g w)) = g w := by
  refine ⟨mem_FP_pair id_mem_FP (mem_FP_pair hf hg),?_⟩
  intro w
  simp only [logBoth,pairFst_pair,pairSnd_pair,and_self]

theorem joined {L K : Language} (hL : L ∈ P) (hK : K ∈ P) :
    ∃ k, ∀ x y : Query, view k x = view k y →
      (packed x ∈ L ↔ packed y ∈ L) ∧ (packed x ∈ K ↔ packed y ∈ K) := by
  obtain ⟨i,l⟩ := (test_iff _).mp hL
  obtain ⟨j,r⟩ := (test_iff _).mp hK
  refine ⟨max i j,fun x y eq => ?_⟩
  exact ⟨decide_eq_decide.mp ((l.mono (le_max_left i j)).constant_on_types eq),
    decide_eq_decide.mp ((r.mono (le_max_right i j)).constant_on_types eq)⟩

/-- If a proposed reconstruction has already been implemented, adding an
arbitrary fixed P measurement does not disable it. -/
theorem read_and_replay (L : Language) (hL : L ∈ P) (g : Word → Word) (hg : g ∈ FP) :
    ∃ z ∈ FP, ∀ w, pairFst (z w) = w ∧
      (w ∈ L ↔ pairFst (pairSnd (z w)) = [true]) ∧ pairSnd (pairSnd (z w)) = g w := by
  obtain ⟨b,hb,ok⟩ := exists_decisionFn_of_mem_P hL
  obtain ⟨fp,read⟩ := copy hb hg
  refine ⟨_,fp,fun w => ⟨(read w).1,?_,(read w).2.2⟩⟩
  rw [(read w).2.1,ok w]
  simp
end
end Archive
