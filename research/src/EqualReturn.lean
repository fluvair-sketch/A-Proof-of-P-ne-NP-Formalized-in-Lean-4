import PageEndpoint

/-! # One formula and one answer address, across the whole ribbon

`Screen` is the public compiler contract. The actual native 3-CNF compiler
is described separately. Neither a hidden chosen witness nor a truth bit is
passed as input to its polynomial encoding map. We apply the old modulus
BEFORE selecting the history: a low-level collision need not survive recoding.
-/
namespace EqualReturn
open PNP Complexity LivePairs LiveFork FixedTests OnePoint Track Orbit
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

abbrev Stats := ℕ × ℕ × (Bool → Bool → ℕ)

def stats (p : Word) : Stats :=
  (p.length,p.count true,fun a b => (p.zip p.tail).count (a,b))

def geometry (q : Query) := (q.1,stats q.2,fun b => stats (child q b).2)

def exposed (k : ℕ) (q : Query) := (view k q,fun b => view k (child q b))

def Physical (q r : Query) := geometry q = geometry r

theorem lengths {q r : Query} (eq : Physical q r) :
    q.1 = r.1 ∧ q.2.length = r.2.length ∧ (packed q).length = (packed r).length ∧
    ∀ b, (packed (child q b)).length = (packed (child r b)).length := by
  have src : q.1 = r.1 := by
    have e := congrArg Prod.fst (show geometry q = geometry r from eq)
    exact e
  have len : q.2.length = r.2.length := congrArg (fun t => t.2.1.1) eq
  exact ⟨src,len,by simp [packed,pair_length,src,len],fun b => by
    simp [packed,child,LiveFork.append,pair_length,len,src]⟩

/-- Even the full vector of sizes may be provided to an arbitrary,
possibly noncomputable, function. There is no list of modulus tests. -/
def sizes (q : Query) := [q.1.length,q.2.length,(packed q).length,
    (packed (child q false)).length,(packed (child q true)).length]

theorem length_blind {q r : Query} (eq : Physical q r) {Y : Type} (f : List ℕ → Y) :
    f (sizes q) = f (sizes r) := by
  obtain ⟨src,len,parent,kids⟩ := lengths eq
  rw [sizes,sizes,src,len,parent,kids,kids]

theorem not_same_word {q r : Query} {a b : Bool} (eq : Physical q r) (l : Forced q a)
    (h : Forced r b) (ne : a ≠ b) {w : Word} (x : q.2 <+: w) (y : r.2 <+: w) : False := by
  obtain ⟨src,len,_⟩ := lengths eq
  have code : q.2 = r.2 := (List.prefix_iff_eq_take.mp x).trans
    ((congrArg (fun i => w.take i) len).trans (List.prefix_iff_eq_take.mp y).symm)
  have same : q=r := Prod.ext src code
  subst r
  exact ne ((h.2 a).mp ((l.2 a).mpr rfl))

structure Screen where
  stage : Query → Query
  uniform : ∃ f ∈ FP, ∀ q, packed (stage q) = f (packed q)
  carries : ∀ q b, Forced q b → Forced (stage q) b
  fixed : ∀ p q a b, Forced p a → Forced q b → p.1 = q.1 → Physical (stage p) (stage q)

variable (B : Screen)

theorem resolution (k : ℕ) : ∃ j, ∀ p q, view j p = view j q →
    exposed k (B.stage p) = exposed k (B.stage q) := by
  obtain ⟨f,hf,e⟩ := B.uniform
  obtain ⟨t,h⟩ := SameCenter.next_bit k
  obtain ⟨j,go⟩ := query_modulus B.stage hf e (max t k)
  refine ⟨j,fun p q eq => ?_⟩
  have g := go p q eq
  exact Prod.ext (lower (le_max_right _ _) g) (funext (h _ _ (lower (le_max_left _ _) g)))

/-- The pair belongs to the image of a SINGLE shape compiler. -/
def PairAt (k : ℕ) := ∃ p q : Query, p.1=q.1 ∧ Forced p false ∧ Forced q true ∧
    Physical (B.stage p) (B.stage q) ∧ exposed k (B.stage p) = exposed k (B.stage q)

def RibbonAt (k : ℕ) {n : ℕ} (t : Thread n) :=
  (∀ i, Forced (B.stage (t.parent i)) (t.bit i)) ∧
  ∀ i j, Physical (B.stage (t.parent i)) (B.stage (t.parent j)) ∧
    exposed k (B.stage (t.parent i)) = exposed k (B.stage (t.parent j))

theorem make {z : Point} (land : Landing z z) (k r : ℕ) :
    ∃ n, ∃ t : Thread n, r ≤ n ∧ RibbonAt B k t ∧ ∀ i, Close k (t.parent i) z := by
  obtain ⟨j,above⟩ := resolution B k
  obtain ⟨n,t,p,size,_,agree⟩ := Dictionary.children land (max j k) r
  refine ⟨n,t,size,⟨fun i => B.carries _ _ (t.forced i),?_⟩,
    fun i a le => (agree i).1 a (le.trans (le_max_right _ _))⟩
  intro i v
  have same := (agree i).2.1.trans (agree v).2.1.symm
  exact ⟨B.fixed _ _ _ _ (t.forced i) (t.forced v) rfl,above _ _ (lower (le_max_left _ _) same)⟩

theorem of_pair (all : ∀ k, PairAt B k) : ArithmeticTransfer.SourceTransfer := by
  apply levels.mpr
  intro k
  obtain ⟨p,q,_,l,r,_,eq⟩ := all k
  have e : view k (child (B.stage p) false) = view k (child (B.stage q) false) :=
    congrFun (congrArg Prod.snd eq) false
  exact ⟨(child (B.stage p) false,child (B.stage q) false),
    ⟨((B.carries _ _ l).2 false).mpr rfl,
      fun bad => Bool.false_ne_true (((B.carries _ _ r).2 false).mp bad)⟩,e⟩

theorem pair_iff : ArithmeticTransfer.SourceTransfer ↔ ∀ k, PairAt B k := by
  refine ⟨?_,of_pair B⟩
  intro src k
  obtain ⟨z,land⟩ := Dictionary.recurrent.mp src
  obtain ⟨n,t,len,arc,_⟩ := make B land k 1
  obtain ⟨i,ei⟩ := both_bits t len false
  obtain ⟨j,ej⟩ := both_bits t len true
  exact ⟨t.parent i,t.parent j,rfl,ei ▸ t.forced i,ej ▸ t.forced j,arc.2 i j⟩

/-- Complete signatures at one higher, fixed, level suffice for a finite
list of ordinary P tests on all three NEW public positions. -/
theorem add_tests (s : Finset Dictionary.Probe) : ∃ k, ∀ p q, exposed k p = exposed k q →
    ∀ H ∈ s, Dictionary.code p H = Dictionary.code q H ∧
      ∀ b, Dictionary.code (child p b) H = Dictionary.code (child q b) H := by
  choose j cap using fun H : Dictionary.Probe => (test_iff H.val).mp H.property
  refine ⟨s.sup j,fun p q e H mem => ?_⟩
  have read {u v : Query} (h : view (s.sup j) u = view (s.sup j) v) :
      Dictionary.code u H = Dictionary.code v H :=
    ((cap H).mono (Finset.le_sup (f:=j) mem)).constant_on_types (u:=packed u) (v:=packed v) h
  exact ⟨read (congrArg Prod.fst e),fun b => read (congrFun (congrArg Prod.snd e) b)⟩
end
end EqualReturn
