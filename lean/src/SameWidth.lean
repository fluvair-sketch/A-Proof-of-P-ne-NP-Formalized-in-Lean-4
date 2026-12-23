import EqualReturn

/-! # A same-address ribbon at a single limit point

All marks on the source thread have the same physical formula after
translation. Even the vector of lengths of all three queries can be
incorporated without giving a different name to any of the marks.
-/
namespace SameWidth
open LivePairs LiveFork EqualReturn FixedTests PNP OnePoint Track Orbit
open scoped Classical
noncomputable section

def Agree (s : Finset Dictionary.Probe) (p q : Query) := ∀ H ∈ s,
  Dictionary.code p H = Dictionary.code q H ∧
  ∀ b, Dictionary.code (child p b) H = Dictionary.code (child q b) H

variable (B : Screen)

def Repeats := ∃ z : Point, ∀ (k m : ℕ) (s : Finset Dictionary.Probe),
    ∃ n, ∃ t : Thread n, m ≤ n ∧ RibbonAt B k t ∧
    (∀ i, Close k (t.parent i) z) ∧
    ∀ i j, sizes (B.stage (t.parent i)) = sizes (B.stage (t.parent j)) ∧
      Agree s (B.stage (t.parent i)) (B.stage (t.parent j))

theorem recur : ArithmeticTransfer.SourceTransfer ↔ Repeats B := by
  constructor
  · intro src
    obtain ⟨z,land⟩ := Dictionary.recurrent.mp src
    refine ⟨z,?_⟩
    intro k m s
    obtain ⟨r,more⟩ := add_tests s
    obtain ⟨n,t,len,arc,near⟩ := make B land (max k r) m
    have weak (a : ℕ) (le : a ≤ max k r) (i j) : exposed a (B.stage (t.parent i)) =
        exposed a (B.stage (t.parent j)) := by
      have eq := (arc.2 i j).2
      have e : view (max k r) (B.stage (t.parent i)) = view (max k r) (B.stage (t.parent j)) :=
        congrArg Prod.fst eq
      have f (b) : view (max k r) (child (B.stage (t.parent i)) b) =
          view (max k r) (child (B.stage (t.parent j)) b) := congrFun (congrArg Prod.snd eq) b
      exact Prod.ext (lower le e) (funext fun b => lower le (f b))
    refine ⟨n,t,len,⟨arc.1,fun i j => ⟨(arc.2 i j).1,weak k (le_max_left _ _) i j⟩⟩,
      fun i a le => near i _ (le.trans (le_max_left _ _)),?_⟩
    exact fun i j => ⟨length_blind (arc.2 i j).1 id,more _ _ (weak r (le_max_right _ _) i j)⟩
  · rintro ⟨_,all⟩
    apply of_pair B
    intro k
    obtain ⟨n,t,len,arc,_⟩ := all k 1 ∅
    obtain ⟨i,ei⟩ := both_bits t len false
    obtain ⟨j,ej⟩ := both_bits t len true
    exact ⟨t.parent i,t.parent j,rfl,ei ▸ t.forced i,ej ▸ t.forced j,arc.2 i j⟩

/-- Closed under arbitrary adaptive uses of the length vector, with
arbitrary additional common information. There is no effectiveness bound. -/
def trace {X : Type} (step : X → List ℕ → X) (q : Query) (x : X) (n : ℕ) :=
  (fun v => step v (sizes q))^[n] x

theorem adaptive {p q : Query} (eq : Physical p q) {X : Type}
    (step : X → List ℕ → X) (x : X) (n : ℕ) : trace step p x n = trace step q x n :=
  length_blind eq (fun v => (fun t => step t v)^[n] x)

/-- An exact semantic barrier: neither a public code nor its assumed
collision makes two equal-width, different requests comparable prefixes. -/
theorem separate_sheets {p q : Query} (f : Forced p false) (g : Forced q true)
    (same : p.1 = q.1) :
    (B.stage p).1 = (B.stage q).1 ∧ (B.stage p).2.length = (B.stage q).2.length ∧
    (B.stage p).2 ≠ (B.stage q).2 := by
  have e := B.fixed _ _ _ _ f g same
  exact ⟨(lengths e).1,(lengths e).2.1,fun h =>
     not_same_word e (B.carries _ _ f) (B.carries _ _ g) Bool.false_ne_true
       (w:=(B.stage q).2) (by rw [h]) List.prefix_rfl⟩
end
end SameWidth
