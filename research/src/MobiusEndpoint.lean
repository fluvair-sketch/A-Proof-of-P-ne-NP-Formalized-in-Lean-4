import RingBridge
import Noise
import CoverGrowth
import OperatorLoop

/-! # A shared local limit, a remembered seam, and a two-lap lift -/
namespace MobiusEndpoint
open TwistSeal OpenRail RingPlay ReturnChoice Memory TwoLaps
open scoped Classical
noncomputable section

/-- For each seed the SAME history through all stages obeys both the
one-return condition and all committed local triples. -/
theorem live (u : Script) (h : allowed u) (s : Seed) :
    (∀ n, 0<n → ∀ b, Valid n b (wire (choose u) s n b) (rung (choose u) s)) ∧
    (∀ m n, 0<m → m ≤ n → ∀ b,
      logLine (choose u) s n b (u m).1 (u m).2 = reply u s m) ∧
    (∀ m n, 0<m → m ≤ n → ∀ b,
      wire (choose u) s n b m (choose u m) = wire (choose u) s n b (-(m:ℤ)-1) (!(choose u m))) ∧
    RingTopology.limit (choose u) s ∈
      closure (RingTopology.arm false) ∩ closure (RingTopology.arm true) := by
  refine ⟨fun n hn => valid _ _ _ hn,fun _ _ hm le b => all_past _ h _ b hm le,?_,RingTopology.touch _ _⟩
  intro m n hm le b
  exact (RingTopology.moving (choose u) s m hm).2 n le b

/-- In the limit with locally named geometric edges, even a simultaneous
choice of ONE return at EVERY positive radius leaves the entire uniform
star model. Requesting two at any one radius is impossible. -/
theorem threshold (D : ℕ → Bool → Prop) :
    (∃ q : Mask, (∀ s, Keeps D (fromMask q s)) ∧
      ∀ i a t, pass i a t ↔ ∃! s, star q s i a = t) ↔
    ∀ n : ℕ, 0<n → ¬ (D n false ∧ D n true) := by
  constructor
  · rintro ⟨q,h,_⟩
    exact (feasible _).mp ⟨_,h (false,false)⟩
  · intro h
    obtain ⟨q,kept,_,all⟩ := RingTopology.common D h
    exact ⟨q,kept,all⟩

/-- Even where both returns are kept via sheet exchange, the two sheets
are not indistinguishable. Their ordered bits differ on every cut. -/
theorem two_laps (X : Table) :
    other (other X) = X ∧ other X ≠ X ∧ (∀ n, zips (pairOf X) n) ∧
    ∀ i, ∃! a, (pairOf X false).rails i a ≠ (pairOf X true).rails i a :=
  ⟨square X,no_fixed X,all_radii X,VisibleSheet.rail_difference (all_radii X 1)⟩

theorem weight_exact (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    (∀ {I : Type} [Fintype I] (x : I → Table) (w : I → ℚ), Noise.dominated p x w →
      (∑ i, w i) ≤ 2*min p (1-p)) ∧
    ∃ w : Noise.Atom → ℚ, Noise.dominated p Noise.source w ∧ (∑ j, w j) = 2*min p (1-p) :=
  ⟨fun _ _ h => Noise.bound h,Noise.optimal p lo hi⟩

/-- The transfer premise is about the actual public inventory, not
about the local history graph, and is not established by this construction. -/
theorem if_available (size : ℕ → ℕ) (large : ∀ i, 0 < size i)
    (h : ∃ z, ∀ k, ¬ RingBridge.commonRing (GermSquare.cell z k) (size k)) :
    PNP.ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP := by
  have src := (RingBridge.criterion size large).mpr h
  exact ⟨src,PNP.ArithmeticTransfer.separation_of_transfer src⟩
end
end MobiusEndpoint
