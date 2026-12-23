import LiftLast

namespace Elevator.Sample
open Complexity LivePairs LiveFork FixedTests PNP.TriangleSimulation
open BalancedBlock (pack tile)
open Ticket (stamp bits entry base group Four)
open scoped Classical
noncomputable section

theorem sensor (n : ℕ) (w : World) :
    Last.probe.answer (packed (entry (form n) (p n) w)) = if w.1=0 then 2 else 1 := by
  let a := delimit (form n).encode ++ (tile (stamp w).1 ++ tile (stamp w).2.1)
  have e : packed (entry (form n) (p n) w) =
      a++tile (stamp w).2.2++List.replicate (4*M n) false := by
    simp only [packed,entry,p,pair,cap,bits,pack,a,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc]
  rw [e,Last.end_tile]
  by_cases c : w.1=0 <;> simp [stamp,c]

theorem readsA : ∃ pick : List ℕ → ℕ, ∀ n w,
    pick (view 3 (entry (form n) (p n) w))=if w.1=0 then 2 else 1 := by
  obtain ⟨g,e⟩ := signature_component (show Last.probe∈inventory 3 from mem_inventory.mpr (by decide))
  exact ⟨g,fun n w => (e _).trans (sensor n w)⟩

theorem two_visits (n : ℕ) :
    adapt (fun w => view 3 (entry (form n) (p n) w)) := by
  obtain ⟨g,h⟩ := readsA
  refine ⟨fun y => if g y=2 then 0 else 1, fun _ _ => 2, fun w => ?_⟩
  have law : ∀ d : Door, (if (if d=0 then 2 else 1 : ℕ)=2 then (0:Door) else 1)=d ∨ 2=d := by decide
  change (if g (view 3 (entry (form n) (p n) w))=2 then (0:Door) else 1)=w.1 ∨ 2=w.1
  rw [h]
  exact law w.1

theorem exact_level (n k h N : ℕ) (hh : h≤4*M n) (size : N≤L n) :
    Four k h N (form n) (p n) ↔ k≤2 := by
  constructor
  · intro a
    by_contra! gt
    have left : base∈group := Finset.mem_insert_self _ _
    have right : turn base∈group := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have same := congrArg Prod.fst (a.past _ left _ right [] (Nat.zero_le _))
    simp only [Elevator.Context.plus,List.append_nil] at same
    have b : view 3 (entry (form n) (p n) base)=view 3 (entry (form n) (p n) (turn base)) :=
      LivePairs.lower (show 3≤k by omega) same
    obtain ⟨g,e⟩ := readsA
    have eq := congrArg g b
    rw [e,e] at eq
    exact (by decide : (2:ℕ)≠1) eq
  · intro le
    have g := example_two n h N hh size
    refine ⟨g.three,g.long,g.names,g.shape,?_⟩
    intro u a v b t lt
    have same := g.past u a v b t lt
    exact Prod.ext (LivePairs.lower le (congrArg Prod.fst same))
      (funext fun i => LivePairs.lower le (congrFun (congrArg Prod.snd same) i))

end
end Elevator.Sample
#print axioms Elevator.Sample.sensor
#print axioms Elevator.Sample.two_visits
#print axioms Elevator.Sample.exact_level
