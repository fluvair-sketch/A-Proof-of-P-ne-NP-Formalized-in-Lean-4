import ThirdFeedback

/-! Discharge the source obligation for BOTH descriptions before
using correctness. For any surviving positive write, exactly the same
four lookup fields really occur on the empty input. The two original
machines have identical full runs on the selected, nonempty input. -/
namespace CoastlineQ.Neighbor
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open NativeJoin
open scoped Classical
noncomputable section

set_option maxHeartbeats 5600000 in
theorem actions (b : Bool) (q : Fin 5) (s a o : Γ) :
    let r := (machine b).δ q s (fun _ => a) o
    (r.1.val=2 ∨ (s=Γ.start ∧ r.2.2.2.1=Dir3.right)) ∧
    (o≠Γ.one → r.2.2.1.toΓ=Γ.one →
      q.val=1 ∧ a=Γ.blank ∧ o=Γ.blank ∧ (s=Γ.one ∨ s=Γ.blank)) := by
  cases b <;> fin_cases q <;> cases s <;> cases a <;> cases o <;> decide

theorem base (b : Bool) :
    Core (machine b) (start b) Test.deadline (upstream (desc b)) (always (desc b)) := by
  refine ⟨fun _ _ => rfl,?_,?_,fun _ _ _ _ => rfl⟩
  · intro t _ m a v _ _ _ _
    let w := v (.inr false)
    let o := v (.inr true)
    change checkBit (desc b) (nextMeta (machine b) (start b).input.cells m w o)=true
    obtain h|⟨s,r⟩ := (actions b m.state ((start b).input.cells m.inputHead) w o).1
    · simp only [checkBit,nextMeta,h];rfl
    · have hit : moveIndex m.inputHead
        ((machine b).δ m.state ((start b).input.cells m.inputHead) (fun _ => w) o).2.2.2.1 = 1 :=
        by rw [r,origin s];rfl
      simp only [checkBit,nextMeta,hit]
      exact Bool.or_true _
  · intro _ i
    cases i with
    | zero => exact (by decide : Γ.start≠Γ.one)
    | succ i => exact (by decide : Γ.blank≠Γ.one)

theorem supported (b : Bool) :
    Feedback.supported (machine b) (start b) Test.deadline (upstream (desc b)) (always (desc b))
      inputTask 35 (state b) := by
  intro row len t m a v dec old
  have tickets := heads_available old.2.2.2.2.1
  obtain ⟨h,k⟩ := (late_iff _ _ _ _ _ _).mp tickets
  have ov : v (.inr true)≠Γ.one := (pair_iff _ _).mp (k rfl) 1 m.outHead rfl
  refine ⟨fun e => Bool.false_ne_true e.1.symm,?_⟩
  rintro ⟨_,positive⟩
  obtain ⟨q,w,o,s⟩ := (actions b m.state ((start b).input.cells m.inputHead)
    (v (.inr false)) (v (.inr true))).2 ov positive
  change checkBit (desc b) m=true at h
  have forced : m.inputHead%2=1 := by simpa [checkBit,q] using h
  have cell := s.resolve_left (odd _ forced)
  have e : m.state=(⟨1,by decide⟩ : Fin 5) := Fin.ext q
  rw [Feedback.realAction,e,cell,w,o]
  exact Origin.empty b

theorem actual_pool (b : Bool) :
    arm (desc b) 35 (pool 35) (width 35+1)=upstream (desc b) := by
  funext t m a v
  exact (both _ (by decide : 0<35) t m a v).2

/-- Correctness enters only through Origin.sound. It is not used
to construct the circuit, establish induction, or find the other
input on which every residual lookup is actually realized. -/
theorem supply (b : Bool) (right : Origin.reliable (machine b) inputTask) :
    (code 35).encode.length≤(pkt b).length^3 ∧
    (∀ r : List Bool, r.length=257 → pair (pair (pkt b) (code 35).encode) r∈body) ∧
    Original yesPkg Calibration.width body (pkt b) := by
  have up := base b
  have pay := supported b
  rw [←actual_pool b] at up pay
  have bound := short b
  rw [code,cost] at bound
  exact Feedback.produce (link b) (layout (desc b) (by decide : 0<35)) up bound right pay

theorem paid_from_other_inputs :
    (code 35).encode.length=3644 ∧
    (∀ b, Feedback.supported (machine b) (start b) Test.deadline
      (upstream (desc b)) (always (desc b)) inputTask 35 (state b)) ∧
    (∀ b, Elevator.History.Correct (machine b) inputTask →
       Original yesPkg Calibration.width body (pkt b)) ∧
    Original yesPkg Calibration.width body (pkt false) ∧ ¬paid true := by
  have fast := Elevator.History.correct_of_time timed
  exact ⟨contrast.1,supported,fun b ok => (supply b (Origin.sound ok)).2.2,
    (supply false (Origin.sound fast)).2.2,contrast.2.2.2.2.2.1⟩

end
end CoastlineQ.Neighbor
#print axioms CoastlineQ.Neighbor.supported
#print axioms CoastlineQ.Neighbor.supply
#print axioms CoastlineQ.Neighbor.paid_from_other_inputs
