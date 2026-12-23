import Shield
import TogglePath

/-! # No restart: many obliged changes on a single verifying extension

Each error record stores its absolute position. The same final witness is
used for every mark in the record, including the earlier changes. A step
may use the true viability of a child in the mathematical existence proof;
only the bounded family of guesses, not that rule, is charged as P.
-/
namespace Track
open PNP LivePairs LiveFork FixedTests OnePoint Palette Recovery TogglePath
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical
noncomputable section

abbrev Mark := Event Name

def refresh {I : Type} (d : I → Bool) (e : Event I) := Function.update d e.name e.bit

def atMark (x w : Word) (e : Mark) : Query := (x,w.take e.pos)

def Means (k : ℕ) (x w : Word) (e : Mark) : Prop :=
  e.pos < w.length ∧ view k (atMark x w e) = e.name ∧
    Forced (atMark x w e) e.bit ∧ packed (atMark x w e) ∉ safe k

theorem history {k n : ℕ} (q : Query) (live : yes q) (miss : packed q ∉ Shield.cover k n)
    (d : Table) : ∃ (w : Word) (l : List Mark), Witness q.1 w ∧ q.2 <+: w ∧
      l.length = n ∧ Valid d l ∧ ∀ e ∈ l, q.2.length ≤ e.pos ∧ Means k q.1 w e := by
  induction n generalizing q d with
  | zero =>
    obtain ⟨w,hw,eq⟩ := live
    exact ⟨w,[],hw,eq,rfl,by simp [Valid],by simp⟩
  | succ n ih =>
    obtain ⟨p,b,_,_,_,ext,forced,wrong,nextLive,nextBad,notSafe⟩ := Shield.play q live miss d
    let e : Mark := ⟨view k (q.1,p),b,p.length⟩
    let d' := refresh d e
    obtain ⟨w,l,hw,pw,len,valid,all⟩ := ih (q.1,p++[b]) nextLive nextBad d'
    have ppre : p <+: w := (List.prefix_append p [b]).trans pw
    have gt : p.length < w.length := by
      have bounds : (p++[b]).length ≤ w.length := pw.length_le
      simpa using bounds
    have exactP : atMark q.1 w e = (q.1,p) :=
      Prod.ext rfl (List.prefix_iff_eq_take.mp ppre).symm
    refine ⟨w,e::l,hw,ext.trans ppre,by rw [List.length_cons,len],?_,?_⟩
    · refine ⟨wrong,?_,valid⟩
      intro a ha
      have more : (p++[b]).length ≤ a.pos := (all a ha).1
      change p.length < a.pos
      simpa using more
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · refine ⟨ext.length_le,?_⟩
        unfold Means
        rw [exactP]
        exact ⟨gt,rfl,forced,fun rescue => notSafe (Shield.inclusive _ _ rescue)⟩
      · have more : (p++[b]).length ≤ a.pos := (all a tail).1
        exact ⟨ext.length_le.trans ((List.prefix_append p [b]).length_le.trans more),(all a tail).2⟩

/-- The levels at which flips occur need not be consecutive. -/
structure Thread (m : ℕ) where
  x : Word
  w : Word
  time : Fin (m+1) → ℕ
  bit : Fin (m+1) → Bool
  accepted : Witness x w
  increasing : StrictMono time
  inside : ∀ i, time i < w.length
  forced : ∀ i, Forced (x,w.take (time i)) (bit i)
  changes : ∀ i : Fin m, bit i.castSucc ≠ bit i.succ

def Thread.parent {m : ℕ} (t : Thread m) (i : Fin (m+1)) : Query := (t.x,t.w.take (t.time i))

theorem Thread.binding {m : ℕ} (t : Thread m) (i : Fin (m+1)) :
    (t.parent i).2 ++ [t.bit i] <+: t.w :=
  all_extensions (t.forced i) _ t.accepted (List.take_prefix _ _)

theorem Thread.strict {m : ℕ} (t : Thread m) {i j : Fin (m+1)} (lt : i < j) :
    (t.parent i).2 <+: (t.parent j).2 ∧ (t.parent i).2.length < (t.parent j).2.length := by
  have h := t.increasing lt
  constructor
  · change t.w.take _ <+: t.w.take _
    rw [List.prefix_iff_eq_take,List.length_take,min_eq_left (t.inside i).le,
      List.take_take,min_eq_left h.le]
  · simp only [Thread.parent,List.length_take,min_eq_left (t.inside i).le,
      min_eq_left (t.inside j).le]
    exact h

/-- A fixed amount of P recovery converts a positive miss to an alternating
thread and an actual negative representative of its whole signature. -/
theorem from_miss (q : Query) (k m : ℕ) (live : yes q)
    (miss : packed q ∉ Shield.cover k ((pool k).card*m + 1)) :
    ∃ (t : Thread m) (neg : Query), t.x = q.1 ∧ q.2 <+: t.w ∧ ¬ yes neg ∧
      ∀ i, q.2.length ≤ t.time i ∧ view k (t.parent i) = view k neg := by
  obtain ⟨w,l,hw,pre,len,valid,marks⟩ := history q live miss (fun _ => false)
  have all : ∀ e ∈ l, e.name ∈ pool k := by
    intro e he
    rw [← (marks e he).2.2.1]
    exact Palette.inside _ _
  obtain ⟨a,u,hu,uniform,up,flip⟩ := TogglePath.extract (pool k) m _ l valid all (by omega)
  have facts (i) : q.2.length ≤ (u i).pos ∧ Means k q.1 w (u i) := marks _ (hu i)
  let t : Thread m := ⟨q.1,w,fun i => (u i).pos,fun i => (u i).bit,hw,up,
    fun i => (facts i).2.1,fun i => (facts i).2.2.2.1,flip⟩
  obtain ⟨neg,hn,eq⟩ := Palette.dead (facts 0).2.2.2.2
  refine ⟨t,neg,rfl,pre,hn,fun i => ⟨(facts i).1,?_⟩⟩
  exact ((facts i).2.2.1.trans (uniform i)).trans
    ((eq.trans ((facts 0).2.2.1.trans (uniform 0))).symm)

/-- A whole zigzag comes from ONE source near the prescribed two-sided point. -/
theorem nearby {z : Point} (hz : Exceptional z) (k m : ℕ) :
    ∃ (q : Query) (t : Thread m) (neg : Query), yes q ∧ t.x = q.1 ∧ q.2 <+: t.w ∧
      ¬ yes neg ∧ (∀ j ≤ k, profile q j = z j) ∧
      ∀ i, q.2.length ≤ t.time i ∧ view k (t.parent i) = view k neg := by
  obtain ⟨q,live,miss,e⟩ := Shield.start hz k ((pool k).card*m + 1) k
  obtain ⟨t,neg,formula,pre,dead,all⟩ := from_miss q k m live miss
  exact ⟨q,t,neg,live,formula,pre,dead,e,all⟩
end
end Track
