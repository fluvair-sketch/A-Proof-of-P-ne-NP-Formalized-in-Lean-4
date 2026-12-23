import HiddenWalk
import HiddenPhase
import Seal
import QuantumCut
import TernarySplit
import HalfMass

/-! # Dynamic contextuality: three separate levels of the conclusion

1. Against point requests there is a causal perpetual strategy, witnessed
   simultaneously by both finite histories. The phase is never common.
2. The limit in the fixed-coordinate topology has a global assignment.
   The parity-only model has noncontextual weight exactly eight sixteenths.
3. A genuine public observation obstruction remains conditional. The
   finite quantum endpoint equality excludes the classical escape event.
-/
namespace DynamicEndpoint
open DoubleRail Counterplay RootGap PNP
open scoped Classical
noncomputable section

/-- The two histories agree at every fixed context in the limit. Any older
reply, unlike an arbitrary fixed context, is already permanent. -/
theorem stream (A : Observer) :
    ∃ (pairing : ℕ → Bool → Board) (z : Board),
      (∀ n b, bounded (2*n+2) (pairing n b) ∧ legal b (pairing n b) ∧
        Boundary.total (pairing n b) (2*n+2) = b ∧
        ∀ i ≤ n, DoubleRail.read (pairing n b) (ask A i) = answer (ask A) i) ∧
      (∀ b v, ∀ᶠ n in Filter.atTop, DoubleRail.read (pairing n b) v = DoubleRail.read z v) ∧
      (∀ v, okAt z v) ∧ (∀ i, Boundary.cut z i = true) := by
  let u := lane (ask A)
  refine ⟨half u,ray u,?_,ContextLimit.eventually_same u,ray_all u,(Boundary.infinite_exact u).2.1⟩
  intro n b
  obtain ⟨bound,law,past⟩ := all_histories A n b
  have p := Boundary.reads _ b (n+1) (by rw [Nat.mul_succ];exact bound) law
  rw [Nat.mul_succ] at p
  exact ⟨bound,law,p,past⟩

/-- The moving boundary is necessary. The common limit is not a finite
assignment, and no finite board meets both sets of constraints. -/
theorem boundary :
    (∀ X r, bounded (2*r) X → ¬ (legal false X ∧ legal true X)) ∧
    (∀ u, ContextLimit.profile (ray u) ∈ closure (ContextLimit.armSet false) ∩
      closure (ContextLimit.armSet true)) ∧
    Disjoint (closure (ContextLimit.lifted false)) (closure (ContextLimit.lifted true)) :=
  ⟨Boundary.no_finite,ContextLimit.both,ContextLimit.separated⟩

/-- The upper bound is attained with eight explicit deterministic infinite
sections. Their weights are in units 1/16, not the separately realized
operator distribution. -/
theorem half_mass :
    (∀ {I : Type} [Fintype I] (x : I → Board) (w : I → ℚ), HalfMass.sub x w → (∑ i, w i) ≤ 8) ∧
    HalfMass.sub OrbitEight.orbit (fun _ => 1) ∧ (∑ _i : OrbitEight.Seed, (1:ℚ)) = 8 :=
  ⟨fun _ _ h => HalfMass.bound h,HalfMass.achieved⟩

/-- In an exact finite operator lift, the terminal identity propagates to
the two root operators, even allowing noncommutation away from a context.
An outcome of identical operators has equal bits; no such result extends. -/
theorem cap_vs_escape {G : Type} [Monoid G] (A : ℕ → QuantumCut.Layer G) (n : ℕ)
    (root : Bool → G) (init : ∀ i, root i = (A 0).left i)
    (balance : ∀ k < n, ∀ i, (A k).right i = (A (k+1)).left i)
    (terminal : ∀ i, (A n).right i = 1) (out : G → Bool) (t : MagicGrid.Triple) :
    ¬ extendsStar t (out (root false)) (out (root true)) := by
  intro extend
  exact ((classify _ _ _).mp extend).2 (congrArg out (QuantumCut.sealed _ _ _ init balance terminal))

/-- Only the public mixed cell is missing, and this is an open premise.
All translations of the history protocol are independent of this assumption. -/
theorem public_iff (stage : ℕ → ℕ) : ArithmeticTransfer.SourceTransfer ↔
    ∃ z : OnePoint.Point, ∀ k, HiddenPhase.dynamic (GermSquare.cell z k) (stage k) :=
  HiddenPhase.criterion stage

theorem if_available {z : OnePoint.Point} (stage : ℕ → ℕ)
    (h : ∀ k, HiddenPhase.dynamic (GermSquare.cell z k) (stage k)) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP := by
  have src := (public_iff stage).mpr ⟨z,h⟩
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src⟩
end
end DynamicEndpoint
