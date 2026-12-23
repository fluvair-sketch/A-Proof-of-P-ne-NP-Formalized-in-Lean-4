import BatteryDecision
import BatteryBudget

/-! Removing just the no-event seed leaves an opposite pair at
each clock time, but restores a correct adaptive rule. -/
namespace Elevator.Battery
open scoped Classical
noncomputable section

theorem recall_all : Decision.Recall log :=
  fun le e => remembers le e

def finiteLog (a t : ℕ) := log (some a) t
def finiteLive (a t : ℕ) := live (some a) t

theorem changing_pair (t : ℕ) :
    finiteLog (t+1) t=finiteLog t t ∧ finiteLive (t+1) t ∧ ¬finiteLive t t := by
  refine ⟨(prior.mpr (Nat.le_succ t)).trans (first_appearance t).1,?_,(opposite t).2⟩
  simp [finiteLive,alive,fired]

theorem finite_events : Decision.solved finiteLog finiteLive := by
  have back : Decision.Recall finiteLog := fun le e => remembers le e
  apply (Decision.strategy finiteLog finiteLive back).mpr
  intro a
  refine ⟨a+1,?_⟩
  rintro ⟨b,e,h⟩
  have eq : b=a := Option.some.inj (fixed_event (Nat.lt_succ_self a) e)
  exact h (by rw [eq])

theorem no_uniform_time (d : ℕ) :
    ¬∃ p : Decision.Rule Log, ∀ a : ℕ, ∃ t≤d, ∃ b,
        Decision.stops finiteLog p a t b ∧ (b=true ↔ finiteLive a t) := by
  rintro ⟨p,ok⟩
  obtain ⟨t,le,b,done,ans⟩ := ok (d+1)
  have same : log (some (d+1)) t=log (some t) t :=
    (prior.mpr (le.trans (Nat.le_succ d))).trans (first_appearance t).1
  have twin : Decision.stops finiteLog p t t b := replay (p:=p) (a:=some (d+1)) done same
  obtain ⟨r,_,c,other,obs⟩ := ok t
  obtain ⟨rfl,rfl⟩ := Decision.unique finiteLog twin other
  have yes : finiteLive (d+1) t := by
    simp [finiteLive,alive,fired,show t<d+1 by omega]
  exact (opposite t).2 (obs.mp (ans.mpr yes))

/-- The crossing target is the current state. All permanently
indistinguishable pairs are identical, yet exactly one seed can
anchor an ambiguity at every finite time. -/
theorem anchor (a : Seed) :
    (∀ t, Decision.contested log live a t) ↔ a=none := by
  constructor
  · intro h
    cases a with
    | none => rfl
    | some a =>
      obtain ⟨b,e,d⟩ := h (a+1)
      exact (d (by rw [fixed_event (Nat.lt_succ_self a) e])).elim
  · rintro rfl t
    exact ⟨some t,(first_appearance t).1,fun h => (opposite t).2 (h.mp (opposite t).1)⟩

theorem only_rival (t : ℕ) (b : Seed) :
    (log none t=log b t ∧ ¬live b t) ↔ b=some t := by
  constructor
  · rintro ⟨same,d⟩
    cases b with
    | none => exact (d (opposite t).1).elim
    | some n =>
      have l := prior.mp same.symm
      have r : n≤t := by simpa [alive,fired] using d
      rw [le_antisymm r l]
  · rintro rfl
    exact ⟨(first_appearance _).1,(opposite t).2⟩

/-- A sensor that supplies the new endpoint as well as the history
suffices on the same strictly decreasing trajectories. -/
def direct (a : Seed) (t : ℕ) := log a (t+1)
theorem direct_works : Decision.solved direct live := by
  refine ⟨fun t z => some (okBefore t z),fun a => ⟨0,_,?_,read_back 0 a⟩⟩
  exact ⟨rfl,fun i lt => (Nat.not_lt_zero _ lt).elim⟩

end
end Elevator.Battery
#print axioms Elevator.Battery.finite_events
#print axioms Elevator.Battery.no_uniform_time
#print axioms Elevator.Battery.anchor
#print axioms Elevator.Battery.only_rival
#print axioms Elevator.Battery.direct_works
