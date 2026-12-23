import LoomEndpoint
import Lookup

/-! # Which tests need a negative oracle?

The search condition here uses only a positive source and failed ordinary
bounded trials. Neither the auxiliary safe set nor the true next bit is
an input to the search. The stronger shape of the resulting limit is a
separate existence theorem.
-/
namespace PositiveTest
open PNP LivePairs FixedTests LiveFork OnePoint Palette Recovery Complexity
open scoped Classical
noncomputable section

def Miss (k n : ℕ) := ∃ q : Query, yes q ∧ packed q ∉ Win (menu k) (n+1)

theorem all_misses (r1 : ArithmeticTransfer.SourceTransfer) (k n : ℕ) : Miss k n := by
  obtain ⟨z,hz⟩ := one_point.mp r1
  obtain ⟨q,hq,no,_⟩ := Palette.avoid hz k _ (Recovery.poly _ (legal k) (n+1))
    (FirstLoss.sound _ _)
  exact ⟨q,hq,no⟩

/-- A complete policy solving all forced forks needs at most one round. -/
theorem correct_escapes (k : ℕ) (d : Table)
    (hd : ∀ q b, Forced q b → d (view k q) = b) (n : ℕ) : ¬ Miss k n := by
  rintro ⟨q,yesQ,miss⟩
  obtain ⟨p,b,_,force,wrong,_⟩ := FirstLoss.loss _ n q yesQ miss _ (covers k d)
  have eq : decide (pair q.1 p ∈ test k d) = d (view k (q.1,p)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    rfl
  exact wrong (eq.trans (hd _ _ force))

/-- The number of permitted recoveries can be prescribed separately at
any fixed level. There is no claim of polynomial time in those parameters. -/
theorem criterion (rounds : ℕ → ℕ) :
    ArithmeticTransfer.SourceTransfer ↔ ∀ k, Miss k (rounds k) := by
  refine ⟨fun h k => all_misses h k _,?_⟩
  intro miss
  apply one_switch.mpr
  unfold Switch
  by_contra absent
  obtain ⟨k,d,ht,hf⟩ : ∃ k d, Exchange.Separates (parents true) (parents false) k d := by
    by_contra no
    obtain ⟨z,pt,pf⟩ := (Exchange.dichotomy _ _).mpr no
    exact absent ⟨z,pf,pt⟩
  have policy : ∀ q b, Forced q b → d (view k q) = b := by
    intro q b force
    cases b
    · exact hf _ force
    · exact ht _ force
  exact correct_escapes k d policy _ (miss k)

/-- The actual separating test on the control pair is at a fixed full
level. This explains why the two positive arms meet in one product but
have disjoint closures in the other product. -/
theorem contrast :
    (∃ z, Separate.Persistent z ∧ z ∈ closure (Separate.query '' Separate.side false) ∧
      z ∈ closure (Separate.query '' Separate.side true)) ∧
    (∃ k, ∀ p ∈ Separate.side false, ∀ q ∈ Separate.side true, view k p ≠ view k q) := by
  refine ⟨Separate.contact,?_⟩
  by_contra no
  apply Lookup.no_lift
  apply (same_limit _ _).mpr
  intro k
  by_contra none
  exact no ⟨k,fun p hp q hq eq => none ⟨q,hq,p,hp,eq.symm⟩⟩

/-- All existentially different full-space descriptions still retain an
open premise. Only the separate-product witness above is unconditional. -/
theorem links :
    (ArithmeticTransfer.SourceTransfer ↔ ∃ z, Orbit.Landing z z) ∧
    ((∃ z, Orbit.Landing z z) ↔ ∃ z, Switch z ∧ Exceptional z) ∧
    ((∃ z, Switch z ∧ Exceptional z) ↔
      Adversary.Loom InfiniteGame.Site InfiniteGame.target InfiniteGame.tests) ∧
    (Adversary.Loom InfiniteGame.Site InfiniteGame.target InfiniteGame.tests ↔
      ∀ k, Miss k 0) := by
  have g := InfiniteGame.mixed.symm.trans (Adversary.mixed_iff_loom _ _ _)
  exact ⟨Dictionary.recurrent,Dictionary.recurrent.symm.trans Orbit.three_closures,
    Orbit.three_closures.symm.trans g,g.symm.trans (criterion (fun _ => 0))⟩
end
end PositiveTest
