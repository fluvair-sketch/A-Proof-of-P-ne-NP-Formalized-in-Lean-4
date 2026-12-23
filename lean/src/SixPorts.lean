import Clockless
import EqualCode

/-! # One footprint across roles, not merely equal parent depths

An ask at `.none` requests the parent. An ask at `.some b` restricts the
answer to b. The latter is NOT a literal child of the new public word.
They are six native SAT questions with exactly the same physical size.
-/
namespace SixPorts
open PNP LivePairs LiveFork EqualReturn FixedTests OnePoint Track Orbit Clockless Book
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

abbrev Role := Option Bool

def original (q : Query) : Role → Query
  | none => q
  | some b => child q b

structure Rack where
  stage : Role → Query → Query
  uniform : ∀ a, ∃ f ∈ Complexity.FP, ∀ q, packed (stage a q) = f (packed q)
  fixed : ∀ p q u v, Forced p u → Forced q v → p.1=q.1 →
    ∀ a b, Physical (stage a p) (stage b q)
  fresh : ∀ p u, Forced p u → ¬ Complexity.SAT.ThreeSAT.Witness (stage none p).1 (stage none p).2
  answer : ∀ p u, Forced p u → ∀ b, yes (child (stage none p) b) ↔ yes (child p b)
  mode : ∀ p u, Forced p u → ∀ b, yes (stage (some b) p) ↔ yes (child (stage none p) b)

variable (R : Rack)

def asScreen : Screen where
  stage := R.stage none
  uniform := R.uniform none
  carries p u h := ⟨R.fresh p u h,fun b => (R.answer p u h b).trans (h.2 b)⟩
  fixed p q a b h k e := R.fixed p q a b h k e none none

theorem transport {p : Query} {b : Bool} (h : Forced p b) (a : Role) :
    yes (R.stage a p) ↔ yes (original p a) := by
  cases a with
  | none => exact iff_of_true (positive ((asScreen R).carries _ _ h)) (positive h)
  | some v => exact (R.mode p b h v).trans (R.answer p b h v)

theorem signals {p : Query} {b : Bool} (h : Forced p b) :
    phase (R.stage none p)=true ∧
    ∀ c, phase (R.stage (some c) p) = decide (c=b) := by
  refine ⟨(decode _).mpr ((transport R h none).mpr (positive h)),fun c => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decode,transport R h,decide_eq_true_eq]
  exact h.2 _

/-- A common physical shape for every role at every marked position. -/
theorem all_clocks {n : ℕ} (t : Thread n) (i j : Fin (n+1)) (a b : Role) :
    let p := R.stage a (t.parent i)
    let q := R.stage b (t.parent j)
    sizes p=sizes q ∧ Physical p q ∧ SignedSweep.script (width p)=SignedSweep.script (width q) := by
  have e := R.fixed _ _ _ _ (t.forced i) (t.forced j) rfl a b
  exact ⟨length_blind e id,e,congrArg SignedSweep.script (same_schedule (lengths e).1)⟩

/-- A fixed limit per role in the NEW observation space. We do not claim
that the limit has the same coordinates as the source before compilation. -/
theorem push {z : Point} (land : Landing z z) (a : Role) :
    ∃ y : Point, ∀ k, ∃ m, ∀ p, Close m p z → Close k (R.stage a p) y := by
  obtain ⟨f,hf,code⟩ := R.uniform a
  choose m go using fun k => query_modulus _ hf code k
  have near (k : ℕ) := realize (triple land).2.1 (m k)
  choose sample _ ok using near
  let y (k : ℕ) := entry k (R.stage a (sample k))
  refine ⟨y,fun k => ⟨(Finset.range (k+1)).sup m,?_⟩⟩
  intro p e j le
  have b : m j ≤ (Finset.range (k+1)).sup m :=
    Finset.le_sup (f:=m) (Finset.mem_range.mpr (by omega))
  have eq := (entry_eq (m j) p (sample j)).mp ((e _ b).trans (ok j _ le_rfl).symm)
  exact (entry_eq j _ _).mpr (go _ _ _ eq)

def Resolved (k : ℕ) (u : Role → Point) {n : ℕ} (t : Thread n) :=
  (∀ i a, Close k (R.stage a (t.parent i)) (u a)) ∧
  (∀ i j a b, Physical (R.stage a (t.parent i)) (R.stage b (t.parent j))) ∧
  (∀ i j a b, SignedSweep.script (width (R.stage a (t.parent i))) =
      SignedSweep.script (width (R.stage b (t.parent j)))) ∧
  (∀ i, phase (R.stage none (t.parent i))=true) ∧
  ∀ i : Fin n, ∀ b, phase (R.stage (some b) (t.parent i.castSucc)) ≠
    phase (R.stage (some b) (t.parent i.succ))

theorem criterion : ArithmeticTransfer.SourceTransfer ↔
    ∃ u : Role → Point, ∀ k m, ∃ n, ∃ t : Thread n, m ≤ n ∧ Resolved R k u t := by
  constructor
  · intro h
    obtain ⟨z,land⟩ := Dictionary.recurrent.mp h
    choose u ok using push R land
    refine ⟨u,fun k m => ?_⟩
    choose level move using fun a => ok a k
    let l := Finset.univ.sup level
    obtain ⟨n,t,_,size,_,touch⟩ := Dictionary.children land l m
    refine ⟨n,t,size,⟨?_,fun i j a b => (all_clocks R t i j a b).2.1,
      fun i j a b => (all_clocks R t i j a b).2.2,
      fun i => (signals R (t.forced i)).1,?_⟩⟩
    · intro i a
      apply move a
      exact fun j le => (touch i).1 _ (le.trans (Finset.le_sup (f:=level) (Finset.mem_univ a)))
    · intro i b
      rw [(signals R (p:=t.parent i.castSucc) (t.forced i.castSucc)).2 b,
          (signals R (p:=t.parent i.succ) (t.forced i.succ)).2 b]
      intro e
      have ne := t.changes i
      have same := decide_eq_decide.mp e
      exact ne ((by decide : ∀ a x y : Bool, (a=x ↔ a=y) → x=y) b _ _ same)
  · rintro ⟨u,all⟩
    apply levels.mpr
    intro k
    obtain ⟨n,t,size,h⟩ := all k 1
    obtain ⟨i,l⟩ := both_bits t size false
    obtain ⟨j,r⟩ := both_bits t size true
    let q (i) := R.stage (some false) (t.parent i)
    have on (i) : yes (q i) ↔ false=t.bit i :=
      (transport R (t.forced i) (some false)).trans ((t.forced i).2 false)
    have e := (h.1 i (some false) k le_rfl).trans (h.1 j (some false) k le_rfl).symm
    exact ⟨(q i,q j),⟨(on i).mpr l.symm,fun bad => Bool.false_ne_true (((on j).mp bad).trans r)⟩,
      (entry_eq k _ _).mp e⟩
end
end SixPorts
