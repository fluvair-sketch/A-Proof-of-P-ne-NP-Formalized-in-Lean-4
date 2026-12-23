import PublicConclusion

/-! Research endpoint. A literal counterexample to determining the
strong-deformation obstruction from the joint recorded observations.
An exact uniform detector of the obstruction would decide an NP-complete
language. The second statement is conditional. It is NOT a separation. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (Built Public)
open Positive.Lap (RunsOn)
open scoped Classical
noncomputable section

theorem result :
    NPComplete Elevator.Middle.original ∧ Elevator.Middle.language∈P ∧
    (Elevator.Middle.compress∈FP ↔ P=NP) ∧
    (∀ d, code d∈FP ∧ solve d∈FP ∧ clocked d∈FP) ∧
    RunsOn family (reply crown) ∧ center crown∈FP ∧
    swapRaw∈FP ∧ Function.Involutive swapRaw ∧ reindexWord∈FP ∧
    ∃ g∈FP, ∃ c∈FP, (∀ x, Built x (g x)) ∧ (∀ x, Positive.compiled x (c x)) ∧
    ∀ w : W, 8≤w.length →
      let z := Free.board w
      (∀ d, Data g c z d) ∧
      observe g c false z = observe g c true z ∧
      tensors z Positive.self Positive.self ∧ tensors z (reply crown) (reply crown) ∧
      (∃! y, bad z y) ∧ ¬shrinks false z ∧ shrinks true z ∧
      (¬∃ J : View → Prop, ∀ d, J (observe g c d z) ↔ shrinks d z) := by
  obtain ⟨_,_,m,p,g,h,c,v,b,t,k⟩ := single_board
  refine ⟨Elevator.Middle.independent_result.1,Elevator.Middle.in_P,Elevator.Middle.exact_cost,
    fun d => ⟨quick d,(given d).2,polynomial d⟩,m,p,swap_fp,involutive,reindex_fp,g,h,c,v,b,t,?_⟩
  intro w l
  have r := k w l
  have a := two_controls w l
  have s := two_returns w
  exact ⟨r.1,identical b t l,a.1,a.2.1,r.2.2.2.1,s.2.1,s.2.2,not_determined b t l⟩

theorem if_equal (e : P=NP) :
    Elevator.Middle.compress∈FP ∧ obstruction∈P ∧
    ∃ H∈FP, RunsOn (fun _ => True) (reply H) ∧ center H∈FP ∧
    ∀ z, z∈obstruction →
      Elevator.Middle.asks z ∧ ¬shrinks false z ∧ shrinks true z ∧
      (∀ a d, center H (pair z a)=reply H (pair (code d z) a)) ∧
      (∀ a d, Positive.yes (code d z) a →
        Positive.exhaustive (code d z) a (center H (pair z a))) := by
  obtain ⟨H,h,r,f,v⟩ := uniform_if e
  have detector : obstruction∈P := e.symm ▸ complete_problem.2.1.1
  refine ⟨Elevator.Middle.exact_cost.mpr e,detector,H,h,r,f,?_⟩
  intro z t
  have yes : on z := Classical.byContradiction (fun m => t ((deformation z).1.mpr m))
  refine ⟨(NameSwap.yes _).mpr ⟨_,yes.2.2⟩,t,(deformation _).2,v _ yes,?_⟩
  intro a d u
  rw [v z yes a d]
  exact r.2.1.2 _ True.intro _ u

/-- To close by this inference alone one still needs an independent
proof. Even a single instance of the proposed trivialization of a
positive obstruction would already have the full strength of R1. -/
def required := Elevator.Middle.compress∈FP → ∃ z∈obstruction, shrinks false z

theorem remaining :
    (required ↔ PNP.ArithmeticTransfer.SourceTransfer) ∧
    (required ↔ P≠NP) ∧
    (PNP.Observation.HasCommonBoundary P obstruction ↔ required) := by
  have a : required ↔ P≠NP := by
    refine ⟨fun h e => ?_,fun n t => (n (Elevator.Middle.exact_cost.mp t)).elim⟩
    obtain ⟨z,p,u⟩ := h (Elevator.Middle.exact_cost.mpr e)
    exact p u
  have r := a.trans Positive.Lap.r1_strength.symm
  exact ⟨r,a,JointObservation.limit.2.1.trans r.symm⟩

end
end KnotRoundTrip.Next.Spot.Ordered
