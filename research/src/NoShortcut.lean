import Dictionary
import Jump
import HardAnswers

/-! # A genuine common return is neither a fixed fast jump nor a fast witness

The exclusion for jumps is unconditional, independent of R1. It applies to
any proposed new prefix computed from the public query alone. It need not
be a valid extension. It does not ban computing a new prefix from a hidden
witness or an unbounded transcript unavailable in the query.
-/
namespace NoShortcut
open PNP LivePairs LiveFork OnePoint FixedTests Track Orbit Filter
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

abbrev Program := {f : Word → Word // f ∈ Complexity.FP}

theorem separates (f : Word → Word) (hf : f ∈ Complexity.FP) :
    ∃ k, ∀ x p : Word, p.length < (f (Complexity.pair x p)).length →
      (f (Complexity.pair x p)).length ≤ x.length + 1 →
      view k (x,p) ≠ view k (x,f (Complexity.pair x p)) := by
  obtain ⟨H,hH,flips⟩ := Jump.color f hf
  obtain ⟨k,cap⟩ := (test_iff H).mp hH
  refine ⟨k,fun x p lo hi e => ?_⟩
  have eq := cap.constant_on_types (u:=Complexity.pair x p)
    (v:=Complexity.pair x (f (Complexity.pair x p))) e
  have same := decide_eq_decide.mp eq
  have bad := same.symm.trans (flips x p lo hi)
  exact iff_not_self bad

theorem on_thread (f : Program) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (t : Thread n) (i j : Fin (n+1)), i < j →
      view k (t.parent i) = view k (t.parent j) → f.1 (packed (t.parent i)) ≠ (t.parent j).2 := by
  obtain ⟨m,sep⟩ := separates f.1 f.2
  refine (eventually_ge_atTop m).mono fun k le n t i j lt e jump => ?_
  have sz : (t.parent j).2.length ≤ t.x.length + 1 :=
    (List.take_prefix (t.time j) t.w).length_le.trans
      (Complexity.SAT.ThreeSAT.witness_length_le _ _ t.accepted)
  have fj : f.1 (Complexity.pair t.x (t.parent i).2) = (t.parent j).2 := jump
  have killed := sep t.x (t.parent i).2
  rw [fj] at killed
  exact killed (t.strict lt).2 sz (lower le e)

/-- The same finite thread defeats every supplied shortcut and every supplied
witness program, and the old and the two child reports match at level k. -/
theorem simultaneous {z : Point} (land : Landing z z) (S : Finset Program) (k m : ℕ) :
    ∃ (n : ℕ) (t : Thread n) (p : Query), m ≤ n ∧ ¬ yes p ∧
      (∀ i, Close k (t.parent i) z ∧ view k (t.parent i) = view k p ∧
        ∀ b, view k (child (t.parent i) b) = view k (child p b)) ∧
      ∀ f ∈ S, ∀ i, ¬ Follow.Ext (t.parent i) (f.1 (packed (t.parent i))) ∧
        ∀ j, i < j → f.1 (packed (t.parent i)) ≠ (t.parent j).2 := by
  have jumpAt := (eventually_all_finset S).mpr (fun f _ => on_thread f)
  have refuseAt := (eventually_all_finset S).mpr (fun f _ => HardAnswers.rejects_eventually f.1 f.2)
  obtain ⟨K,le,ok,avoid⟩ := ((eventually_ge_atTop k).and (jumpAt.and refuseAt)).exists
  obtain ⟨n,t,p,len,no,eq⟩ := Dictionary.children land K m
  refine ⟨n,t,p,len,no,fun i => ⟨fun j hj => (eq i).1 j (hj.trans le),
    lower le (eq i).2.1,fun b => lower le ((eq i).2.2 b)⟩,?_⟩
  intro f hf i
  exact ⟨avoid f hf z (Or.inl (triple land).2) _ ((eq i).1 K le_rfl),
    fun j lt => ok f hf n t i j lt ((eq i).2.1.trans (eq j).2.1.symm)⟩
end
end NoShortcut
