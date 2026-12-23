import ReverseSignature
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# One pair space for the original extension language

The coordinates are the complete inventories on the actual encoding of a pair,
not columns selected after seeing their outcomes. A witness may change with the
level, and neither endpoint is required to be an input from a prescribed board.
-/
namespace LivePairs
open PNP
open PNP.PrefixLanguage (Word Live)
open PNP.TriangleSimulation (signature signature_refines signature_finite)
open SolverImage (key ShadowSplit live_iff_back r1_shadow)
open Filter

abbrev Query := Word × Word
abbrev Pair := Query × Query

def yes (q : Query) := Live q.1 q.2
def view (k : ℕ) (q : Query) := key k q.1 q.2
def opp (p : Pair) := yes p.1 ∧ ¬ yes p.2
def same (k : ℕ) (p : Pair) := view k p.1 = view k p.2

theorem lower {k l : ℕ} (h : k ≤ l) {x y : Query}
    (eq : view l x = view l y) : view k x = view k y := by
  obtain ⟨drop,hd⟩ := signature_refines h
  exact (hd (Complexity.pair x.1 x.2)).symm.trans
    ((congrArg drop eq).trans (hd (Complexity.pair y.1 y.2)))

theorem small (k : ℕ) : (Set.range (view k)).Finite := by
  obtain ⟨L,h⟩ := signature_finite k
  exact L.finite_toSet.subset (by rintro _ ⟨q,rfl⟩;exact h (Complexity.pair q.1 q.2))

theorem split_iff (k : ℕ) : ShadowSplit k ↔ ∃ p : Pair, opp p ∧ same k p := by
  constructor
  · rintro ⟨x,p,y,q,h,a,b⟩
    exact ⟨((x,p),(y,q)),⟨(live_iff_back _ _).mpr a,fun l => b ((live_iff_back _ _).mp l)⟩,h⟩
  · rintro ⟨⟨⟨x,p⟩,y,q⟩,⟨a,b⟩,h⟩
    exact ⟨x,p,y,q,h,(live_iff_back _ _).mp a,fun l => b ((live_iff_back _ _).mpr l)⟩

theorem levels : ArithmeticTransfer.SourceTransfer ↔ ∀ k, ∃ p : Pair, opp p ∧ same k p :=
  r1_shadow.trans (forall_congr' split_iff)

/-- A single generalized pair; the same ultrafilter couples the two sides. -/
structure Paired (U : Ultrafilter Pair) : Prop where
  split : ∀ᶠ p in (U : Filter Pair), opp p
  fixed : ∀ k, ∀ᶠ p in (U : Filter Pair), same k p

/-- One may thin to an arbitrary unbounded collection of complete levels. -/
theorem sparse : ArithmeticTransfer.SourceTransfer ↔
    ∀ b : ℕ, ∃ k ≥ b, ∃ p : Pair, opp p ∧ same k p := by
  rw [levels]
  constructor
  · exact fun h b => ⟨b,le_rfl,h b⟩
  · intro h b
    obtain ⟨k,le,p,hp,eq⟩ := h b
    exact ⟨p,hp,lower le eq⟩

theorem one_coupling : ArithmeticTransfer.SourceTransfer ↔ ∃ U, Paired U := by
  rw [levels]
  constructor
  · intro h
    choose a ha sameA using h
    obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    refine ⟨U.map a,⟨?_,?_⟩⟩
    · change ∀ᶠ i in (U : Filter ℕ), opp (a i)
      exact Eventually.of_forall ha
    · intro k
      change ∀ᶠ i in (U : Filter ℕ), same k (a i)
      exact (Eventually.filter_mono hU (eventually_ge_atTop k)).mono
        (fun i hi => lower hi (sameA i))
  · rintro ⟨U,h⟩ k
    exact (h.split.and (h.fixed k)).exists

/-- Every particular decoder, rather than a predetermined small menu. -/
theorem Paired.reader {U : Ultrafilter Pair} (h : Paired U) (r : Transfer.Reader) :
    ∀ᶠ p in (U : Filter Pair), r.answers p.1.1 p.1.2 = r.answers p.2.1 p.2.2 :=
  (h.fixed r.level).mono fun _ e => congrArg r.decode e

/-- The two projected limits in the ORIGINAL polynomial-time observation space
are identical, even though one contains the positive language and the other does not. -/
theorem Paired.original {U : Ultrafilter Pair} (h : Paired U) :
    ∃ a b : Ultrafilter Word, Projection.project a = Projection.project b ∧
      PrefixLanguage.language ∈ a ∧ PrefixLanguage.language ∉ b := by
  classical
  let code (q : Query) := Complexity.pair q.1 q.2
  let left (p : Pair) := code p.1
  let right (p : Pair) := code p.2
  have mem (q : Query) : code q ∈ PrefixLanguage.language ↔ yes q :=
    Complexity.mem_pairLang_pair Live q.1 q.2
  refine ⟨U.map left,U.map right,?_,?_,?_⟩
  · apply Set.ext
    intro T
    change (∀ᶠ p in (U : Filter Pair), left p ∈ T.val) ↔ (∀ᶠ p in (U : Filter Pair), right p ∈ T.val)
    obtain ⟨k,cap⟩ := ClockBridge.captured_of_mem_P_of_sweep ClockBridge.markedSweep T.property
    apply eventually_congr
    refine (h.fixed k).mono (fun p eq => ?_)
    have sameTest := cap.constant_on_types (u:=left p) (v:=right p) eq
    simpa only [decide_eq_decide] using sameTest
  · change ∀ᶠ p in (U : Filter Pair), left p ∈ PrefixLanguage.language
    exact h.split.mono (fun p hp => (mem p.1).mpr hp.1)
  · intro bad
    change ∀ᶠ p in (U : Filter Pair), right p ∈ PrefixLanguage.language at bad
    obtain ⟨p,split,hit⟩ := (h.split.and bad).exists
    exact split.2 ((mem p.2).mp hit)
end LivePairs
