import Orbit
import InfiniteGame

/-! # Recurrent landing and one dictionary for all adaptive histories -/
namespace Dictionary
open PNP LivePairs LiveFork FixedTests OnePoint Track Orbit
open scoped Classical
noncomputable section

/-- In each finite recording, take the first visited parent as the new
starting point. No concatenation of incompatible recordings is used. -/
theorem rebase {h z : Point} (land : Landing h z) : Landing z z := by
  intro k m
  obtain ⟨n,q,t,p,length,_,_,_,_,no,dead,atZ⟩ := land k m
  refine ⟨n,t.parent 0,t,p,length,positive (t.forced 0),rfl,List.take_prefix _ _,
    (atZ 0).2,no,dead,fun i => ⟨?_,(atZ i).2⟩⟩
  change (t.w.take (t.time 0)).length ≤ t.time i
  rw [List.length_take]
  exact (min_le_left _ _).trans (t.increasing.monotone (Fin.zero_le _))

theorem recurrent : ArithmeticTransfer.SourceTransfer ↔ ∃ z, Landing z z := by
  constructor
  · intro src
    obtain ⟨_,z,land⟩ := iff_single.mp src
    exact ⟨z,rebase land⟩
  · rintro ⟨z,land⟩
    exact iff_single.mpr ⟨z,z,land⟩

abbrev Probe := ↥Complexity.P

def code (q : Query) (H : Probe) := decide (packed q ∈ H.val)

/-- The adversary gives one answer per P test, not one choice per round.
Each finite record, including all corrections, remains supported by a
single formula and one actual witness; a dead input shares the report. -/
def Supported (z : Point) (d : Probe → Bool) (s : Finset Probe) (k m : ℕ) :=
  ∃ (n : ℕ) (t : Thread n) (p : Query), m ≤ n ∧ ¬ yes p ∧ Close k p z ∧
    (∀ i, Close k (t.parent i) z) ∧
    ∀ H ∈ s, code p H = d H ∧ ∀ i, code (t.parent i) H = d H

theorem dictionary {z : Point} (h : Landing z z) :
    ∃ d, ∀ s k m, Supported z d s k m := by
  have stable (H : Probe) : ∃ n b, ∀ q, profile q n = z n → code q H = b := by
    obtain ⟨n,cap⟩ := (test_iff H.val).mp H.property
    obtain ⟨p,_,e⟩ := LimitPoint.recover entry _ (triple h).2.2 n
    refine ⟨n,code p H,fun q eq => ?_⟩
    exact cap.constant_on_types (u:=packed q) (v:=packed p)
      ((entry_eq n q p).mp (eq.trans e.symm))
  choose level d ok using stable
  refine ⟨d,fun s k m => ?_⟩
  let K := max k (s.sup level)
  obtain ⟨n,_,t,p,length,_,_,_,_,no,neg,all⟩ := h K m
  have le : k ≤ K := le_max_left _ _
  refine ⟨n,t,p,length,no,fun j hj => neg j (hj.trans le),
    fun i j hj => (all i).2 j (hj.trans le),fun H hh => ?_⟩
  have bound : level H ≤ K := (Finset.le_sup (f:=level) hh).trans (le_max_right k _)
  exact ⟨ok H _ (neg _ bound),fun i => ok H _ ((all i).2 _ bound)⟩

def queries (d : Probe → Bool) (C : ℕ → List (Probe × Bool) → Option Probe) : ℕ → List Probe
  | 0 => []
  | n+1 => let l := queries d C n; (C n (l.map fun t => (t,d t))).toList ++ l

/-- C sees the entire transcript before every move and need not have a
computable scheduling rule. D commits first. Every finite prefix is real. -/
theorem all_schedules : ArithmeticTransfer.SourceTransfer ↔
    ∃ z d, ∀ (C : ℕ → List (Probe × Bool) → Option Probe) (n k m : ℕ),
      Supported z d (queries d C n).toFinset k m := by
  constructor
  · intro r1
    obtain ⟨z,land⟩ := recurrent.mp r1
    obtain ⟨d,h⟩ := dictionary land
    exact ⟨z,d,fun C n k m => h _ k m⟩
  · rintro ⟨z,d,all⟩
    apply one_point.mpr
    refine ⟨z,close_side _ ?_,close_side _ ?_⟩
    · intro k
      obtain ⟨n,t,_,_,_,_,near,_⟩ := all (fun _ _ => none) 0 k 0
      exact ⟨t.parent 0,positive (t.forced 0),near 0⟩
    · intro k
      obtain ⟨_,_,p,_,no,near,_⟩ := all (fun _ _ => none) 0 k 0
      exact ⟨p,no,near⟩

/-- Up to a prescribed finite resolution both children also match, not
just the parent. The choice of resolution is made before the actual thread. -/
theorem children {z : Point} (h : Landing z z) (k m : ℕ) :
    ∃ (n : ℕ) (t : Thread n) (p : Query), m ≤ n ∧ ¬ yes p ∧
      ∀ i, Close k (t.parent i) z ∧ view k (t.parent i) = view k p ∧
        ∀ b, view k (child (t.parent i) b) = view k (child p b) := by
  obtain ⟨l,hl⟩ := SameCenter.next_bit k
  obtain ⟨n,_,t,p,length,_,_,_,_,no,near,all⟩ := h (max k l) m
  refine ⟨n,t,p,length,no,fun i => ?_⟩
  have align (a) (le : a ≤ max k l) : view a (t.parent i) = view a p :=
    (entry_eq a _ _).mp (((all i).2 a le).trans (near a le).symm)
  exact ⟨fun j hj => (all i).2 j (hj.trans (le_max_left _ _)),
    align k (le_max_left _ _),hl _ _ (align l (le_max_right _ _))⟩
end
end Dictionary
