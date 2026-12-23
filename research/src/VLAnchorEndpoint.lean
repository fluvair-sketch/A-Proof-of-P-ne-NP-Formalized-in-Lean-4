import VLAnchorControl
import VLAnchorSearch

/-!
An unconditional amplification theorem. The first equivalence quantifies
over arbitrary proposed FP word functions and every polynomial additive
allowance, even restricted to a fixed set with an FP solution. It reduces
the ordinary question exactly; it does not establish either truth value.
-/
namespace VerifierLift.Anchor
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open Loop (baseCost debt precision panel)

def under (f : Word → Word) (p : Polynomial ℕ) (y : Word) :=
  ∃ u : Joint (panel f y), u.precise (precision y) ∧
    u.cost (precision y) ≤ precision y*(baseCost y + p.eval y.length)

def Bounded : Prop :=
  ∃ f ∈ FP, ∃ p : Polynomial ℕ, ∀ y ∈ visible, under f p y

def Excess : Prop :=
  ∀ f ∈ FP, ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ x : Word, N ≤ x.length ∧
    x ∈ SAT.language ∧ N ≤ (expand x).length ∧ expand x ∈ visible ∧
    (∀ k, Width (panel f (expand x)) k →
      baseCost (expand x)+p.eval (expand x).length < k) ∧
    (∀ u : Joint (panel f (expand x)), u.precise (precision (expand x)) →
      precision (expand x)*(baseCost (expand x)+p.eval (expand x).length) <
        u.cost (precision (expand x)))

theorem under_iff (f : Word → Word) (p : Polynomial ℕ) (y : Word) :
    under f p y ↔ debt f y ≤ p.eval y.length := by
  have l := (Loop.exact_program f y).2.2
  constructor
  · rintro ⟨u,acc,lim⟩
    have cost := l.2 (show Pay (panel f y) (precision y) (u.cost (precision y))
      from ⟨u,acc,rfl⟩)
    have le := Nat.le_of_mul_le_mul_left (cost.trans lim)
      (show 0<precision y by unfold precision;omega)
    omega
  · intro h
    obtain ⟨u,acc,c⟩ := l.1
    exact ⟨u,acc,c.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))⟩

theorem bounded_iff : Bounded ↔ P=NP := by
  constructor
  · rintro ⟨f,hf,p,h⟩
    apply collapse hf ((eval_fp p).add (UnaryFn.const 1)) 0
    intro x _ _
    exact Nat.lt_succ_of_le ((under_iff f p (expand x)).mp (h _ (included _ _)))
  · intro eq
    obtain ⟨f,hf,good⟩ := Loop.viable.mpr eq
    exact ⟨f,hf,0,fun y _ => (under_iff _ _ _).mpr (by rw [good];exact Nat.zero_le _)⟩

theorem excess_iff : Excess ↔ P≠NP := by
  constructor
  · intro gap equal
    obtain ⟨f,hf,p,h⟩ := bounded_iff.mpr equal
    obtain ⟨x,_,_,_,ok,_,no⟩ := gap f hf p 0
    obtain ⟨u,acc,c⟩ := h _ ok
    exact not_lt_of_ge c (no u acc)
  · intro sep f hf p N
    obtain ⟨x,large,sat,big⟩ := unbounded sep hf p (N+1)
    have lim := ample (count x) x
    have sz : N≤(expand x).length := by
      have a : x.length≤count x := Nat.le_mul_of_pos_right _ (by omega)
      unfold expand
      omega
    have e := Loop.exact_program f (expand x)
    refine ⟨x,by omega,sat,sz,included _ _,fun k width => ?_,fun u good => ?_⟩
    · exact lt_of_lt_of_le (Nat.add_lt_add_left big _) (e.2.1.2 width)
    · have lo := e.2.2.2 (show Pay _ _ (u.cost (precision (expand x))) from ⟨u,good,rfl⟩)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left big _)
        (by unfold precision;omega)) lo

theorem result :
    visible ∈ P ∧ solve ∈ FP ∧
    (∀ y ∈ visible, ThreeSAT.Witness y (solve y)) ∧
    expand ∈ FP ∧ (∀ x, expand x ∈ visible) ∧
    (Bounded ↔ P=NP) ∧ (Excess ↔ Loop.Pressure) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ Excess) :=
  ⟨visible_P,solve_fp,fun _ h => h,expand_fp,fun x => included _ x,bounded_iff,
    excess_iff.trans Loop.pressure_iff.symm,
    BarrierRoundTrip.Positive.Lap.r1_strength.trans excess_iff.symm⟩

end
end VerifierLift.Anchor
