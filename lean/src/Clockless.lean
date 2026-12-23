import SignedSweep
import SameWidth

/-! # No remaining difference of step counts

The label on the middle step is not elapsed time. The algorithm is
allowed to see the full clock schedule: it is identical on every board
of the same formula. Only one candidate is verified by a visit.
-/
namespace Clockless
open EqualReturn PNP LivePairs LiveFork SignedSweep Book OnePoint Track Orbit
open scoped Classical
noncomputable section

def phase (q : Query) := (mid (width q) (hit q) none).isSome

def valid (q : Query) (c : Paint) := policy (width q) (hit q) c

theorem decode (q : Query) : phase q = true ↔ yes q :=
  (Latch.detects _ _).trans (semantics q)

theorem orientation {q : Query} {c : Paint} (h : valid q c) : diff c none = phase q :=
  unique h none

theorem always (q : Query) : ∃ c, valid q c := ⟨_,feasible _ _⟩

theorem direction {q : Query} {b : Bool} (h : Forced q b) (a : Bool) :
    phase (child q a) = decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  rw [decode,decide_eq_true_eq]
  exact h.2 _

theorem same_schedule {p q : Query} (eq : p.1=q.1) : width p = width q := by
  let f (x : PNP.PrefixLanguage.Word) := (x.length+1) + (WordTape.tape prior (x.length+1)).size
  exact congrArg f eq

theorem same_steps {p q : Query} (eq : Physical p q) (a b : Bool) :
    script (width (child p a)) = script (width (child q b)) :=
  congrArg script (same_schedule (lengths eq).1)

/-- The full list of executed instructions, not just its cardinality,
is the same. The two endpoints obey incompatible signed transports. -/
theorem opposite {p q : Query} {a b : Bool} (l : Forced p a) (r : Forced q b)
    (ne : a ≠ b) (eq : Physical p q) (trial : Bool) :
    script (width (child p trial)) = script (width (child q trial)) ∧
    ∀ x y, valid (child p trial) x → valid (child q trial) y →
      diff x none ≠ diff y none := by
  refine ⟨same_steps eq _ _,?_⟩
  intro x y hx hy
  rw [orientation hx,orientation hy,direction l,direction r]
  cases a <;> cases b <;> cases trial <;> first | contradiction | decide

/-- Translate an entire witness thread to the single common answer
position, including the synchronized trials on both sides. -/
def Swaps (k : ℕ) {n : ℕ} (t : Thread n) (B : Screen) :=
  RibbonAt B k t ∧ ∀ i : Fin n, ∀ b,
    let p := child (B.stage (t.parent i.castSucc)) b
    let q := child (B.stage (t.parent i.succ)) b
    script (width p) = script (width q) ∧ phase p ≠ phase q

theorem all_levels (B : Screen) : ArithmeticTransfer.SourceTransfer ↔
    ∃ z : Point, ∀ k m, ∃ n, ∃ t : Thread n,
      m ≤ n ∧ Swaps k t B ∧ ∀ i, Close k (t.parent i) z := by
  constructor
  · intro h
    obtain ⟨z,land⟩ := Dictionary.recurrent.mp h
    refine ⟨z,fun k m => ?_⟩
    obtain ⟨n,t,large,arc,c⟩ := make B land k m
    refine ⟨n,t,large,⟨arc,?_⟩,c⟩
    intro i trial
    have eq := (arc.2 i.castSucc i.succ).1
    have o := opposite (arc.1 i.castSucc) (arc.1 i.succ) (t.changes i) eq trial
    exact ⟨o.1,by
      obtain ⟨x,hx⟩ := always (child (B.stage (t.parent i.castSucc)) trial)
      obtain ⟨y,hy⟩ := always (child (B.stage (t.parent i.succ)) trial)
      simpa only [orientation hx,orientation hy] using o.2 x y hx hy⟩
  · rintro ⟨z,h⟩
    apply of_pair B
    intro k
    obtain ⟨n,t,len,⟨arc,_⟩,_⟩ := h k 1
    obtain ⟨i,ei⟩ := both_bits t len false
    obtain ⟨j,ej⟩ := both_bits t len true
    exact ⟨t.parent i,t.parent j,rfl,ei ▸ t.forced i,ej ▸ t.forced j,arc.2 i j⟩
end
end Clockless
