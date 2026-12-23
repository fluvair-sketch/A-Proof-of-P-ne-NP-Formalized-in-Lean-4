import ThreeCorners

/-! # The direction of the proof: return first, comparison second

The two-score evaluation law is stated explicitly. Its derivation by the
compiler in the paper is separate. No hypothetical solution is passed to
an attempt. The comparison is signed, not an absolute gap.
-/
namespace ActualGap
open CheckedMenu LivePairs FixedTests
open scoped Classical
noncomputable section

structure Scale where
  cost : Query → Word → Int
  low : Query → Int
  step : Query → Int
  pos : ∀ q, 0 < step q
  law : ∀ q w, cost q w=if Follow.Ext q w then low q else low q + step q

def gap (c : Scale) (f : Program) (q : Query) (w : Word) :=
  c.cost q (f.val (packed q)) - c.cost q w

theorem plus (c : Scale) (f : Program) (q : Query) (w : Word) :
    gap c f q w = c.step q ↔ CaseIV.counter f q w := by
  have p := c.pos q
  unfold gap CaseIV.counter good
  rw [c.law,c.law]
  by_cases a : Follow.Ext q (f.val (packed q)) <;> by_cases b : Follow.Ext q w <;>
    simp [a,b] <;> omega

theorem minus (c : Scale) (f : Program) (q : Query) (w : Word) :
    gap c f q w = -c.step q ↔ good f q ∧ ¬Follow.Ext q w := by
  have p := c.pos q
  unfold gap good
  rw [c.law,c.law]
  by_cases a : Follow.Ext q (f.val (packed q)) <;> by_cases b : Follow.Ext q w <;>
    simp [a,b] <;> omega

theorem sign_is_essential (c : Scale) (f : Program) (q : Query) (hit : good f q)
    (w : Word) (bad : ¬Follow.Ext q w) :
    gap c f q w = -c.step q ∧ ¬∃ z, gap c f q z = c.step q := by
  refine ⟨(minus c f q w).mpr ⟨hit,bad⟩,?_⟩
  rintro ⟨z,hz⟩;exact ((plus c f q z).mp hz).2 hit

theorem clock (c : Scale) (f : Program) (q : Query) (w : Word) (x : SelfClock.Four) :
    gap c f q w = c.step q ↔ EightWitness.mark {f} q w x := by
  rw [plus,CaseIV.reverse_bit f q w x]

theorem solver_first (c : Scale) : PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ f : Program, ∃ q w, gap c f q w=c.step q := by
  simp only [plus,CaseIV.missing]

theorem after_menu (c : Scale) : PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ S : Finset Program, ∃ q w, Follow.Ext q w ∧ ∀ f ∈ S, gap c f q w=c.step q := by
  constructor
  · intro h S
    obtain ⟨f,covers⟩ := dominate S
    obtain ⟨q,w,e,no⟩ := CaseIV.missing.mp h f
    exact ⟨q,w,e,fun r m => (plus c r q w).mpr ⟨e,covers _ no r m⟩⟩
  · intro h;apply (solver_first c).mpr;intro f
    obtain ⟨q,w,_,eq⟩ := h {f}
    exact ⟨q,w,eq f (Finset.mem_singleton_self _)⟩

theorem fixed_source_cannot_work (c : Scale) (q : Query) :
    ¬ ∀ f : Program, ∃ w, gap c f q w = c.step q := by
  intro all
  obtain ⟨w,e⟩ := all fallback
  obtain ⟨f,h⟩ := hardwire q ⟨w,((plus _ _ _ _).mp e).1⟩
  obtain ⟨z,ez⟩ := all f
  exact ((plus _ _ _ _).mp ez).2 h
end
end ActualGap
