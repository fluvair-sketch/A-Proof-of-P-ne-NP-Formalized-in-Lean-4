import FlatCycle
import QuartetBridge

/-! The very same pair (4,0) is achieved on every protected triangle simultaneously, including a negative source with no coherent four sheets. This tests a strict subset of all possible loops. The return on any other loop is left unconstrained. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Four Obs four hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Quartet (Local honest cost exactSync)
def clears (F : Quartet.Family) := ∀ j, cost F j=4 ∧ ∃ r : Quartet.Routes F j,
  (∀ p i, r.atEnd p i=i) ∧ r.V=0
theorem all_at_once (z : W) : Local z (table z) ∧ clears (table z) :=
  ⟨legal_all z,fun j => ⟨spend z j,routes z j,fun _ _ => rfl,still z j⟩⟩
theorem any_source (z : W) :
    (∃ F, Local z F ∧ clears F) ∧
    ((∃ F, honest z F ∧ clears F) ↔ Tandem.test z) := by
  refine ⟨⟨_,all_at_once z⟩,⟨fun ⟨_,h,_⟩ => (Quartet.honest_iff _).mp ⟨_,h⟩,?_⟩⟩
  intro y
  obtain ⟨a,v,l⟩ := Quartet.cheap_assignment y
  refine ⟨_,⟨Quartet.const_local v,_,Quartet.const_glue a z⟩,fun j =>
    ⟨?_,Quartet.identical a j,fun _ _ => rfl,Quartet.stationary a j⟩⟩
  unfold Quartet.cost
  have t (q : Key) : Quartet.ticks (Quartet.pick (Quartet.constant a) (last j q) (gateY j q)) =
      4*(a (gateY j q)).toNat := by
    simp only [Quartet.ticks,Quartet.pick,Quartet.constant];omega
  simp_rw [t,←Finset.mul_sum]
  change 4*Quartet.load a j=4
  rw [l,Nat.mul_one]

theorem printed_control (x : W) (s : Bool) :
    let b := Fourth.middle x
    let v := Quartet.payload s b
    (Local v (table v) ∧ clears (table v)) ∧
    ((∃ F, honest v F ∧ clears F) ↔ Fourth.slots b s=20) ∧
    (∀ F, Quartet.optimal v F 0 → ∀ r : Quartet.Routes F 0, r.V=8) :=
  ⟨all_at_once _,(any_source _).2.trans (Quartet.occupancy x s),
    fun _ h => Quartet.all_moves (Quartet.nonempty ..) h⟩

theorem two_prices (x : W) :
    let v := Quartet.payload true (Fourth.middle x)
    (Local v (table v) ∧ clears (table v)) ∧
    (Quartet.exactSync v 0 ↔ x∈SAT.language) ∧
    (Fourth.oddSlot (Fourth.middle x) → ¬∃ F, honest v F) ∧
    (∀ f, Fourth.discount f x ↔ (∃ F, honest v F ∧ clears F) ∧
      Fourth.issue x∉BarrierRoundTrip.Positive.Lap.solved f) := by
  dsimp only
  have g := (Quartet.entered true _).trans (Fourth.Tail.right x)
  refine ⟨all_at_once _,(Quartet.sync_iff (Quartet.nonempty ..)).trans g,?_,fun f => ?_⟩
  · rw [Fourth.pin_slot,Quartet.honest_iff,g];exact fun h => h
  rw [Fourth.precise,(any_source _).2,g]

theorem counterexample :
    ∃ z, Local z (table z) ∧ clears (table z) ∧ 0<Tandem.span z ∧ ¬∃ F, honest z F := by
  let x := Fourth.Tail.fixture false
  have no : x∉SAT.language := fun p => Bool.false_ne_true ((Fourth.Tail.cases_exact _).mp p)
  exact ⟨_,(two_prices x).1.1,(two_prices x).1.2,Quartet.nonempty ..,
    (two_prices x).2.2.1 ((Fourth.pin_slot x).mpr no)⟩

end
end KnotRoundTrip.Next.AnyTicket.Flat
