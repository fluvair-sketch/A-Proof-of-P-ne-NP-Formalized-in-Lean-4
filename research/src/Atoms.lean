import ZeroFiber

/-!
# The zero point is a boundary question, not a missed finite test case

Each individual live input has an exposed private coordinate. Thus the
constant zero vector is never an actual positive-source report. The
quantifier at issue is uniform finite coverage, not per-instance success.
-/
namespace Atoms
open PNP LivePairs FixedTests Observation ZeroFiber Book Invariant Shutters Shutters.Node
open Complexity
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

theorem wire_inj : Function.Injective wire := by
  intro x y e
  have a := congrArg pairFst e
  have b := congrArg pairSnd e
  simp only [wire,pairFst_pair] at a
  simp only [wire,pairSnd_pair] at b
  have src : packed x.q = packed y.q := by simpa only [payload,pairFst_pair] using congrArg pairFst b
  refine faithful (RawWire.bits_inj a) (Prod.ext ?_ ?_) ?_
  · simpa only [packed,pairFst_pair] using congrArg pairFst src
  · simpa only [packed,pairSnd_pair] using congrArg pairSnd src
  · simpa only [payload,pairSnd_pair] using congrArg pairSnd b

theorem short (p : Page) : (address p).length ≤ cap p.q := by
  unfold address word
  split
  next h => rw [List.length_replicate];exact h.le
  next ne =>
    split
    next lt => exact (tape _).len _ (Book.lift (le_of_not_gt ne) lt)
    next => exact Nat.zero_le _

theorem length (p : Page) : (wire p).length ≤ 16+2*(packed p.q).length+cap p.q := by
  have h := short p
  simp only [wire,payload,bits,pair_length,List.length_cons,List.length_nil]
  omega

/-- For a bit which is true on one finite source only, a large enough
complete level identifies all of its positive addresses. -/
theorem finite_input {q : Query} (f : Page → Bool) (tiny : ∀ p, f p = true → p.q=q) :
    ∃ L ∈ P, ∀ p, f p = true ↔ wire p ∈ L := by
  let K := 16 * (16+2*(packed q).length+cap q+2)
  let Q (v : List ℕ) := ∃ x : Page, f x = true ∧ TriangleSimulation.signature K (wire x) = v
  refine ⟨{w | Q (TriangleSimulation.signature K w)},FPPred.mem_P (FixedTests.read K Q),?_⟩
  intro p
  constructor
  · exact fun h => ⟨p,h,rfl⟩
  · rintro ⟨x,hx,e⟩
    have bnd := length x
    rw [tiny x hx] at bnd
    have eq := IndexProbe.isolate (wire x) (wire p) K (by unfold K;omega) e
    exact wire_inj eq ▸ hx

theorem atom {q : Query} (y : yes q) :
    ∃ z : Sensor, ∀ r, output r z = true ↔ r=q := by
  obtain ⟨c,hc⟩ := every q
  let bit : Page → Bool := fun p => if p.q=q then c p.node else false
  have stable : Stable bit := by
    rintro ⟨r,x,h⟩
    by_cases e : r=q
    · subst r
      simp only [bit,Book.next,ite_eq_left rfl,hc x h]
    · simp only [bit,Book.next,ite_eq_right e]
  have small : ∀ p, bit p = true → p.q = q := by
    intro p h
    by_contra bad
    simp [bit,bad] at h
  let z : Sensor := ⟨bit,stable,finite_input bit small⟩
  refine ⟨z,fun r => ?_⟩
  rw [output,decide_eq_true_eq]
  change (bit (startAt r false) ≠ bit (startAt r true)) ↔ r = q
  by_cases e : r=q
  · subst r
    have ne := hc.start_pair.mpr ((semantics q).mpr y)
    simp [startAt,bit,ne]
  · simp [startAt,bit,e]

theorem exactly (q : Query) : output q = blank ↔ ¬ yes q := by
  refine ⟨?_,dead⟩
  intro eq h
  obtain ⟨z,ok⟩ := atom h
  exact Bool.false_ne_true ((congrFun eq z).symm.trans ((ok q).mpr rfl))

theorem no_positive : blank ∉ output '' OnePoint.pos := by
  rintro ⟨q,hq,e⟩
  exact (exactly _).mp e hq
end
end Atoms
