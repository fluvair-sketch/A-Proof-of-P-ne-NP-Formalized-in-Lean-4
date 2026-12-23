import WovenWindows

/-! # An actual checked clock sampled against the reweaving axis

The menus are cumulative in verified coverage, not necessarily in syntax.
Each standard strip survives the preceding cutoff and becomes filled by
the next. Different times in a strip are separated by actual prefix length.
No infinite plate or extra test bit is supplied to the checked program.
-/
namespace CrossClock
open LivePairs CheckedMenu OneStream TimeLimit WovenWindows Filter FixedSheet
open scoped Classical
noncomputable section

def growing (M : Menus) := ∀ ⦃i j⦄, i ≤ j → hit M i ⊆ hit M j

def X (h : Joint) (a : Packet) (t : ℕ) := plus (walk h t) a.1
def Y (h : Joint) (a : Packet) (t : ℕ) := minus (walk h t) a.1

def band (M : Menus) (c : ℕ → ℕ) (i : ℕ) (q : Query) :=
  q ∈ hit M (c (i+1)) ∧ q ∉ hit M (c i)

def pixel (M : Menus) (c : ℕ → ℕ) (A : ℕ → Packet) (i t : ℕ) (q : Query) : Int :=
  if band M c i q ∧ q.2.length = (A i).1.1.2.length + t then 1 else 0

theorem lengthX (h : Joint) (a : Packet) (t : ℕ) :
    (X h a t).2.length=a.1.1.2.length+t := by
  simp [X,plus,LiveFork.append,← same_walk,width]

theorem disjoint {M : Menus} (inc : growing M) {c : ℕ → ℕ} (up : StrictMono c)
    {i j : ℕ} {q : Query} (a : band M c i q) (b : band M c j q) : i=j := by
  rcases lt_trichotomy i j with l|e|g
  · exact (b.2 (inc (up.monotone l) a.1)).elim
  · exact e
  · exact (a.2 (inc (up.monotone g) b.1)).elim

theorem dark {M : Menus} {q : Query} (no : ¬ yes q) (c : ℕ → ℕ) (A : ℕ → Packet) (i t : ℕ) :
    pixel M c A i t q = 0 := by
  apply ite_eq_right
  intro x
  obtain ⟨f,_,ok⟩ := (hit_iff _ _ _).mp x.1.1
  exact no (sound f q ok)

theorem pulse {M : Menus} (inc : growing M) {c : ℕ → ℕ} (up : StrictMono c)
    {A : ℕ → Packet} {h : Joint} {i t : ℕ}
    (fires : band M c i (X h (A i) t)) (off : ¬ yes (Y h (A i) t)) (j s : ℕ) :
    pixel M c A j s (X h (A i) t) - pixel M c A j s (Y h (A i) t) =
      if i=j ∧ t=s then 1 else 0 := by
  rw [dark off,sub_zero]
  have cell : (band M c j (X h (A i) t) ∧ (X h (A i) t).2.length=(A j).1.1.2.length+s) ↔
      (i=j ∧ t=s) := by
    constructor
    · rintro ⟨seen,l⟩;have e := disjoint inc up fires seen;subst j
      exact ⟨rfl,Nat.add_left_cancel ((lengthX _ _ _).symm.trans l)⟩
    · rintro ⟨rfl,rfl⟩;exact ⟨fires,lengthX _ _ _⟩
  simp only [pixel,cell]

variable {M : Menus} {h : Joint} {D : Set LivePairs.Pair}

def can (h : Joint) (D : Set LivePairs.Pair) :=
  ∀ k N old S, ∃ a : Packet, a.1 ∈ D ∧ window h k N old S a

/-- The next time cutoff is chosen after the finite board, not before it. -/
theorem sample (rows : can h D) (paid : cofinal M) (k H : ℕ → ℕ) (ban : ℕ → Finset Query) :
    ∃ (c : ℕ → ℕ) (A : ℕ → Packet), c 0=0 ∧ StrictMono c ∧ ∀ i,
      (A i).1 ∈ D ∧ window h (k i) (H i) (ban i) (M (c i)) (A i) ∧
      ∀ t ≤ H i, band M c i (X h (A i) t) := by
  choose a mem ok using fun (i n : ℕ) => rows (k i) (H i) (ban i) (M n)
  have later (i n : ℕ) : ∃ m > n, ∀ t ≤ H i, X h (a i n) t ∈ hit M m := by
    have all : ∀ᶠ m in atTop, ∀ t ∈ Finset.range (H i+1), X h (a i n) t ∈ hit M m := by
      apply (eventually_all_finset _).mpr
      intro t ht
      have le : t ≤ H i := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      have live : yes (X h (a i n) t) := ⟨_,(ok i n t le).1⟩
      exact (TimeLimit.real paid _).mono fun _ e => e.mpr live
    obtain ⟨m,l,success⟩ := ((eventually_gt_atTop n).and all).exists
    exact ⟨m,l,fun t ht => success t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))⟩
  choose nextL up yesAt using later
  let c : ℕ → ℕ := Nat.rec 0 (fun i n => nextL i n)
  refine ⟨c,fun i => a i (c i),rfl,strictMono_nat_of_lt_succ (fun i => up i (c i)),?_⟩
  intro i;refine ⟨mem _ _,ok _ _,fun t le => ⟨yesAt i (c i) t le,?_⟩⟩
  exact fun good => good (ok i (c i) t le).2.2.2.2.2

/-- A rectangular Kronecker identity of arbitrary height on the same
admissible family. The observation index may be prescribed independently
of the deadline. The reverse implication uses only the zero-time column. -/
theorem weave (soundD : ∀ p ∈ D, opp p) (paid : cofinal M) (inc : growing M)
    (H : ℕ → ℕ) (ban : ℕ → Finset Query) :
    JointLimit.Contact D ↔ ∃ (h : Joint) (c : ℕ → ℕ) (A : ℕ → Packet),
      StrictMono c ∧ (∀ i, (A i).1 ∈ D ∧ window h i (H i) (ban i) (M (c i)) (A i)) ∧
      ∀ i t, t ≤ H i → ∀ j s, pixel M c A j s (X h (A i) t) - pixel M c A j s (Y h (A i) t) =
        if i=j ∧ t=s then 1 else 0 := by
  constructor
  · intro sourceD
    obtain ⟨_,h,_,_,_,supply⟩ := WovenWindows.source soundD sourceD
    obtain ⟨c,A,_,up,all⟩ := sample supply paid id H ban
    refine ⟨h,c,A,up,fun i => ⟨(all i).1,(all i).2.1⟩,fun i t le => ?_⟩
    exact pulse inc up ((all i).2.2 t le) ((all i).2.1 t le).2.1
  · rintro ⟨h,c,A,_,support,_⟩
    apply (JointLimit.paired_limit D).mpr
    intro k;refine ⟨(A k).1,(support k).1,?_⟩
    have eq := ((support k).2 0 (Nat.zero_le _)).2.2.1
    simpa [plus,minus,walk,LiveFork.append,LivePairs.same] using eq
end
end CrossClock
