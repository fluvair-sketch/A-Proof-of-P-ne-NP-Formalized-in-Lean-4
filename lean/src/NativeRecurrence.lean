import ReturnTree
import SourceLift
import RepairBit
import AllNo

/-! # A repeated two-way return on the original SAT prefix language

This theorem does not postulate an abstract pruning game. It consumes
one concrete finite failure of the existing shield. A nearby failure is
available at each budget IF a source boundary point exists. -/
namespace NativeRecurrence
open LivePairs LiveFork OnePoint Palette FixedTests Recovery Complexity ReturnTree
open scoped Classical
noncomputable section

abbrev Color (k : ℕ) := ↥(pool k)
def report (k : ℕ) (q : Query) : Color k := ⟨view k q,inside _ _⟩

def extend {k : ℕ} (d : Color k → Bool) : Palette.Table :=
  fun c => if h : c ∈ pool k then d ⟨c,h⟩ else false

theorem reads {k : ℕ} (d : Color k → Bool) (q : Query) :
    extend d (view k q) = d (report k q) := by
  simp [extend,inside,report]

/-- The current prefix grows along the actual run. At the offending
parent the wrong child dies; the other child is the new live start. -/
def edge (k : ℕ) : Step Query (Color k) Bool := fun q c b y =>
  ∃ (p : List Bool) (d : Color k → Bool) (i : ℕ), i ≤ q.1.length+1 ∧
    (pulse (test k (extend d)))^[i] (packed q) = pair q.1 p ∧ q.2 <+: p ∧
    Forced (q.1,p) b ∧ report k (q.1,p)=c ∧ d c ≠ b ∧
    y=(q.1,p++[b]) ∧ yes y

theorem growth {k : ℕ} {q y : Query} {c : Color k} {b : Bool} (h : edge k q c b y) :
    y.1=q.1 ∧ q.2 <+: y.2 ∧ q.2.length < y.2.length ∧ yes y := by
  obtain ⟨p,_,_,_,_,pre,_,_,_,rfl,live⟩ := h
  have le := pre.length_le
  exact ⟨rfl,pre.trans (List.prefix_append _ _),by simp;omega,live⟩

/-- No external tree or spectrum hypothesis: all policy tables are in
the old fixed-level menu, and all restart positions have been paid for. -/
theorem branching {k n : ℕ} (q : Query) (ok : yes q) (lost : packed q ∉ Shield.cover k n) :
    full (edge k) n q := by
  induction n generalizing q with
  | zero => trivial
  | succ n ih =>
    choose p b i le fired pre force wrong live miss _ using
      fun d : Color k → Bool => Shield.play q ok lost (extend d)
    obtain ⟨c,each⟩ := LossPalette.all_choices (I:=Bool)
      (fun d : Color k → Bool => report k (q.1,p d))
    refine ⟨c,fun wanted => ?_⟩
    obtain ⟨d,same,choice⟩ := each (!wanted)
    have nope := wrong d
    rw [reads,same,choice] at nope
    have matched : b d = wanted :=
      (by decide : ∀ x y : Bool, (!y) ≠ x → x=y) _ _ nope
    rw [← matched]
    let y : Query := (q.1,p d ++ [b d])
    refine ⟨y,⟨p d,d,i d,le d,fired d,pre d,force d,same,?_,rfl,live d⟩,ih y (live d) (miss d)⟩
    rw [choice];exact nope

theorem local_fan (k h : ℕ) (q : Query) (live : yes q)
    (lost : packed q ∉ Shield.cover k (Fintype.card (Color k)*h+1)) :
    ∃ c, fan (edge k) c (h+1) q :=
  ReturnTree.repeated _ _ _ (branching _ live lost)

theorem fixed_source {z : Point} (hz : Exceptional z) (k h j : ℕ) :
    ∃ q, yes q ∧ (∀ t ≤ j, profile q t=z t) ∧ ∃ c, fan (edge k) c (h+1) q := by
  obtain ⟨q,live,bad,near⟩ := Shield.start hz k (Fintype.card (Color k)*h+1) j
  exact ⟨q,live,near,local_fan k h q live bad⟩
end
end NativeRecurrence
