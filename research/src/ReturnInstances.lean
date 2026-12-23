import ReturnWindow
import LiftExposure

/-! Unconditional control on all the native level-two reports of
one fixed reverse compiler. Unlike MiddleBoards, this is the model
where the first receipt still decodes the old assignment prefix. -/
namespace Elevator.ReturnSample
open Complexity LivePairs FixedTests BarrierRoundTrip
open Reverse (Slot quiet ReadAt fee decisions)
open scoped Classical
noncomputable section

theorem plenty (h N : ℕ) : ∃ n, roomy n h ∧ h≤B n ∧ N≤B n := by
  let n := 2*(h+47)^2+h+N
  have lim : n+14<B n := Nat.lt_two_pow_self
  refine ⟨n,?_⟩
  change 2*(h+47)^2≤B n ∧ _ ∧ _
  have s : 2*(h+47)^2+h+N+14<B n := lim
  omega

theorem joint {G : W → W} (g : StaticCompiler G) (h N : ℕ) :
    ∃ n, Ticket.Four 2 h N (form n) (p n) ∧ Ticket.Carries (form n) (p n) ∧
    quiet G 2 h (form n) (p n) ∧
    (∀ a : Slot, ∀ u v : World,
      Thread.see 2 (G (form n).encode) (Reverse.port (query n u) a)=
      Thread.see 2 (G (form n).encode) (Reverse.port (query n v) a)) ∧
    (∀ D, ReadAt 2 D → 4≤fee (decisions G (form n) (p n) D)) := by
  obtain ⟨n,w,d,e⟩ := plenty h N
  have t := four n h N d e
  have q := actual g w
  exact ⟨n,t,Ticket.carry t,q,whole g w,fun _ f => Reverse.mismatch q f⟩

theorem both_scales :
    ∃ G, StaticCompiler G ∧ (∀ h N, ∃ n,
      Ticket.Four 2 h N (form n) (p n) ∧ quiet G 2 h (form n) (p n)) ∧
      ((∀ k, Reverse.rightOnly G k) ↔ P≠NP) ∧ (Reverse.Responder G ↔ P=NP) := by
  obtain ⟨G,g⟩ := build
  refine ⟨G,g,fun h N => ?_,Reverse.right_only_iff g.1,Reverse.complete_iff g.1⟩
  obtain ⟨n,c,_,q,_⟩ := joint g h N
  exact ⟨n,c,q⟩

end
end Elevator.ReturnSample
#print axioms Elevator.ReturnSample.joint
#print axioms Elevator.ReturnSample.both_scales
