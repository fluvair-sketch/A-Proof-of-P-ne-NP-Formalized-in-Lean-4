import SingleReset
import SingleContinuous

/-! For each of the 39 original requests, both witnesses live
in the SAME formula and differ at a single named index. A missing
fortieth cannot be inferred from their perfect delivery. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

theorem common (r : occupied true s t h x y l) (z : Bits) (b : Bool) :
    safe z b (raw s t h x y l) := by
  obtain ⟨a,m⟩ := raw_ok r z b
  refine ⟨⟨a.1.1,a.1.2.1,a.1.2.2.1,fun g => a.1.2.2.2.1 (by rw [g]),?_⟩,a.2⟩
  unfold raw
  split
  · simp [Gate.extra]
  exact fun _ t => t

theorem paid (g : Overall.clean z) (r : occupied true s t h x y l) (b : Bool) :
    verified z b s t h x y l (ticket s t h x y l b z) :=
  deliver g (common r z _) (raw_ok r z b).2

theorem just_one (g : Overall.clean z) (r : occupied true s t h x y l) :
    let a := ticket s t h x y l true z
    let w := ticket s t h x y l false z
    verified z true s t h x y l a ∧ verified z false s t h x y l w ∧
      a.length=w.length ∧ a.length=size z ∧
      (∀ i, Assignment.get a i≠Assignment.get w i ↔ i = Overall.N z) := by
  have u := paid g r true
  have v := paid g r false
  refine ⟨u,v,(Assignment.ofFn_length _ _).trans (Assignment.ofFn_length _ _).symm,
    Assignment.ofFn_length _ _,fun i => ⟨fun m => ?_,?_⟩⟩
  · exact Classical.byContradiction fun k => m (equal_away _ _ k)
  intro e
  rw [e,u.2.1,v.2.1];decide

theorem extra (g : Overall.clean z) :
    target z true (issue z true high) ∧
      (¬∃ w, target z false w) ↔ ¬Tandem.test z := by
  rw [and_iff_right (high_ticket g),present g]

theorem witness_barrier (g : Overall.clean z) :
    (¬∃ w, target z false w) ↔ ¬Gate.based (allSlots z false false) (allSlots z false true) := by
  rw [total,total,←Gate.geometric g,Gate.raw_parity g,present g]
  simp

theorem four (z : Bits) (g : Overall.clean z) :
    (¬Tandem.test z ↔ ¬ContractibleSpace ↥(rays z false true)) ∧
    ContractibleSpace ↥(rays z false false) ∧
    ContractibleSpace ↥(rays z true true) ∧
    ContractibleSpace ↥(rays z true false) := by simp [fills g]

theorem supply (eq : P=NP) :
    (∃ R∈FP, planned R) ∧ ∀ n, ∃ z : Bits, n≤z.length ∧ Elevator.Middle.asks z ∧
    emit z∈ThreeSAT.language ∧ Overall.compress (emit z)=z ∧
    (∀ s t h x y l, occupied true s t h x y l → ∀ b,
      verified z b s t h x y l (ticket s t h x y l b z)) ∧
    target z true (issue z true high) ∧ (¬∃ w, target z false w) ∧
      ¬Gate.based (allSlots z false false) (allSlots z false true) := by
  refine ⟨choice.mpr eq,fun n => ?_⟩
  obtain ⟨g,v,k,u⟩ := Gate.data n false
  have r := (extra g).mpr (fun t => Bool.false_ne_true (u.mp t))
  exact ⟨Gate.sample n false,by omega,v,(success _).mpr g,returns _,
    fun _ _ _ _ _ _ a b => paid g a b,r.1,r.2,(witness_barrier g).mp r.2⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single
