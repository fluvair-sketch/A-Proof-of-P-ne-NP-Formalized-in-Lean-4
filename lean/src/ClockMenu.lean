import ClockLast
import FairCover

/-! Time in this module is the stage number in a cofinal sequence of
finite sets of checked FP programs. It is NOT a transition count of
one machine. The cumulative version also works for nonnested menus. -/
namespace BarrierRoundTrip.Timing.Stage
open Complexity CheckedMenu LivePairs OneStream
open Stars (W live vertex edge)
open Shores (SAT3 repeated)
open Thread (Built ports allowed)
open scoped Classical
noncomputable section

def query (y a : W) : Query := (pairFst y,Stars.stem a)
def batch (M : Menus) (T : ℕ) := (Finset.range T).biUnion M
theorem included {M : Menus} {t T : ℕ} (le : t<T) : M t ⊆ batch M T :=
  fun _ h => Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr le,h⟩

def seen (M : Menus) (y a : W) (T : ℕ) :=
  decide (vertex y a ∧ ∃ f ∈ batch M T, good f (query y a))

theorem answer {y a : W} (v : vertex y a) (f : Program) :
    good f (query y a) ↔ edge y a (f.val (FixedTests.packed (query y a))) :=
  (and_iff_right v).symm

theorem active {y a : W} (v : vertex y a) : yes (query y a) ↔ live y a :=
  ⟨fun ⟨w,h⟩ => ⟨w,v,h⟩,fun ⟨w,_,h⟩ => ⟨w,h⟩⟩

variable {M : Menus}

theorem complete (c : cofinal M) (y a : W) :
    (∃ t, seen M y a t=true) ↔ live y a := by
  constructor
  · rintro ⟨t,e⟩
    rw [seen,decide_eq_true_iff] at e
    obtain ⟨v,f,_,h⟩ := e
    exact ⟨_,(answer v f).mp h⟩
  · intro l
    have v := Thread.valid_live l
    obtain ⟨f,hit⟩ := hardwire _ ((active v).mpr l)
    obtain ⟨N,cover⟩ := c {f}
    have e : ¬miss (M N) (query y a) := fun bad =>
      cover N le_rfl _ bad f (by simp) hit
    unfold miss at e
    push Not at e
    obtain ⟨g,m,ok⟩ := e
    exact ⟨N+1,decide_eq_true ⟨v,g,included (by omega : N < N+1) m,ok⟩⟩

def sweep (c : cofinal M) (y : W) : Search y where
  yes := seen M y
  empty a := by simp [seen,batch]
  grows a i j le h := by
    rw [seen,decide_eq_true_iff] at h
    obtain ⟨v,f,p,ok⟩ := h
    obtain ⟨t,m,q⟩ := Finset.mem_biUnion.mp p
    exact decide_eq_true ⟨v,f,included (lt_of_lt_of_le (Finset.mem_range.mp m) le) q,ok⟩
  correct := complete c y

/-- A sufficiently late failure of the cumulative clock also avoids
any one finite checked set chosen before the input. -/
theorem escape (c : cofinal M) (s : Finset Program) :
    ∃ B : ℕ, ∀ y a, vertex y a → (sweep c y).yes a B=false → miss s (query y a) := by
  obtain ⟨n,cover⟩ := c s
  refine ⟨n+1,fun y a v no => cover n le_rfl _ ?_⟩
  intro f p ok
  have on : (sweep c y).yes a (n+1)=true :=
    decide_eq_true ⟨v,f,included (Nat.lt_succ_self n) p,ok⟩
  exact Bool.false_ne_true (no.symm.trans on)

/-- For every nonempty fibre the direct prefix is an easy public
ticket. At the vacancy the old second-route query is dead. Thus the
vacancy itself cannot be used as a difficult positive query. -/
def straight (y a : W) : Query := (pairFst y,Pinned.easy ++ a)
def copyPrefix : Program := ⟨pairSnd,pairSnd_mem_FP⟩
theorem straight_fast {y a : W} (b : Shores.linked y) (v : vertex y a) :
    good copyPrefix (straight y a) := by
  have proof := (Plain.present b v Weave.OddCube.origin).2.2.1
  simp only [good,copyPrefix,FixedTests.packed,pairSnd_pair]
  exact ⟨proof,List.prefix_rfl⟩

theorem vacancy {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    good copyPrefix (straight y h) ∧ ¬yes (query y h) :=
  ⟨straight_fast ok.1 u.1,mt (active u.1).mp u.2⟩

theorem any_solver (eq : P = NP) : ∃ f : Program, solves f := by
  by_contra no
  apply PNP.ArithmeticTransfer.separation_of_transfer _ eq
  apply CheckedMenu.r1.mpr
  intro f
  by_contra! win
  exact no ⟨f,win⟩

theorem uniform (c : cofinal M) (eq : P = NP) :
    ∃ B : ℕ, ∀ y x, (sweep c y).done x B := by
  obtain ⟨f,all⟩ := any_solver eq
  obtain ⟨B,r⟩ := escape c {f}
  refine ⟨B,fun y x a _ l => ?_⟩
  have v := Thread.valid_live l
  cases h : (sweep c y).yes a B
  · exact (r _ _ v h f (by simp) (all _ ((active v).mpr l))).elim
  · rfl

theorem from_zero {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x))
    (f : Program) (all : ∀ x ∈ SAT3, good f (query (g x) (repeated x false))) :
    P = NP := by
  have q := Plain.Trace.entry_fp fp
  have dec : FPPred (fun z => z ∈ domain f) := exists_decisionFn_of_mem_P (poly f)
  apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply (dec.comp q).of_iff
  intro x
  have v := ((ok x).2.1 (repeated x false)).mpr List.length_replicate
  exact (agrees f (query (g x) (repeated x false))).trans
    ⟨fun h => (Plain.zero_live (ok x)).mp ⟨_,(answer v f).mp h⟩,all x⟩

def horizon (c : cofinal M) (g : W → W) (x : W) := (sweep c (g x)).finish x

theorem bounded (c : cofinal M) {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    (∃ B : ℕ, ∀ x, horizon c g x ≤ B) ↔ P = NP := by
  constructor
  · rintro ⟨B,all⟩
    obtain ⟨f,dom⟩ := dominate (batch M B)
    apply from_zero fp ok f
    intro x sat
    by_contra lost
    have ready := ((sweep c (g x)).by_finish x B).mpr (all x)
    have on := ready (repeated x false) (allowed.mpr List.length_replicate)
      ((Plain.zero_live (ok x)).mpr sat)
    simp only [sweep,seen,decide_eq_true_iff] at on
    obtain ⟨_,a,p,hit⟩ := on
    exact dom _ lost a p hit
  · intro eq
    obtain ⟨B,r⟩ := uniform c eq
    exact ⟨B,fun x => ((sweep c _).by_finish _ _).mp (r _ x)⟩

theorem unbounded (c : cofinal M) {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    (∀ B, ∃ x, B < horizon c g x) ↔ P ≠ NP := by
  rw [ne_eq,← bounded c fp ok]
  push Not
  rfl
end
end BarrierRoundTrip.Timing.Stage
#print axioms BarrierRoundTrip.Timing.Stage.escape
#print axioms BarrierRoundTrip.Timing.Stage.vacancy
#print axioms BarrierRoundTrip.Timing.Stage.bounded
#print axioms BarrierRoundTrip.Timing.Stage.unbounded
