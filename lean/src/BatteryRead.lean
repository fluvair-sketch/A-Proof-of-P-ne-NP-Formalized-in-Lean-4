import BatteryPanel

/-! Native row reports, every legal old candidate check, and a
comparison with a single unrestricted input bit. -/
namespace Elevator.Battery.Panel
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Bits := Screen.Bits
abbrev Native := ℕ × (Bits → Prop) × (Bits → Circuit.I → List ℕ) ×
  (ℕ → ℕ → ℕ → ℕ → Prop)
def native (y : Bits) : Native :=
  (y.length, Static.valid y,
   fun a i => if Static.valid y a then obs 2 (packed (Static.base y)) (Static.main a i) else [],
   fun k i j l => i<k ∧ j<k ∧ l<2*k ∧ Wall.succeeds y k i j l)

theorem native_eq {x y : Bits} (e : Screen.reports x y) : native x=native y := by
  refine Prod.ext e.1 (Prod.ext (funext fun a => propext (e.2.1 a)) (Prod.ext ?_ ?_))
  · funext a i
    change (if Static.valid x a then _ else _) = (if Static.valid y a then _ else _)
    by_cases h : Static.valid x a
    · rw [ite_eq_left h,ite_eq_left ((e.2.1 a).mp h)]
      exact e.2.2.1 _ h _ _
    · rw [ite_eq_right h,ite_eq_right (mt (e.2.1 a).mpr h)]
  · funext k i j l
    exact propext (and_congr_right fun t => and_congr_right fun u =>
      and_congr_right fun w => e.2.2.2 _ _ _ _ t u w)

theorem native_blind (φ : CNF) : blind φ native := native_eq (Screen.twins φ)

def probe (y : Bits) := Circuit.atBit y 632

theorem read_flag (b : Bool) (φ : CNF) : probe (Screen.board b φ)=b := by
  have w : Screen.begin.length≤632 := Screen.size.1.le
  rw [probe,Circuit.atBit,Screen.block,List.getElem?_append_right w,Screen.size.1,Nat.sub_self]
  rfl

theorem seen (φ : CNF) : ¬blind φ probe := by
  rw [blind,read_flag,read_flag];decide

theorem release (φ : CNF) :
    Decision.solved (observe φ probe) (now φ) ∧
    Decision.solved (observe φ probe) (original φ) := by
  exact ⟨Classical.byContradiction fun h => seen φ ((now_iff φ probe).mp h).2,
    Classical.byContradiction fun h => seen φ ((original_iff φ probe).mp h).2⟩

theorem all_public (φ : CNF) :
    Decision.solved (observe φ id) (now φ) ∧
    Decision.solved (observe φ id) (original φ) := by
  have d : ¬blind φ (@id Bits) := Screen.distinct φ
  exact ⟨Classical.byContradiction fun h => d ((now_iff φ _).mp h).2,
    Classical.byContradiction fun h => d ((original_iff φ _).mp h).2⟩

def checkBit : Language := {y | ¬probe y=true}
theorem fast : checkBit∈P := by
  have bit : FPPred (fun y => probe y=true) := FPPred.getBit id_mem_FP (UnaryFn.const 632)
  exact FPPred.mem_P bit.not

theorem true_source {φ : CNF} (sat : φ.Satisfiable) (b : Bool) :
    Screen.board b φ∈checkBit ↔ Screen.board b φ∈Circuit.closed := by
  simp only [checkBit,Set.mem_ofPred_eq,read_flag,Screen.language,sat,and_true]

theorem separation (φ : CNF) :
    (¬Decision.solved (observe φ native) (now φ) ↔ φ.Satisfiable) ∧
    (¬Decision.solved (observe φ native) (original φ) ↔ φ.Satisfiable) :=
  ⟨(now_iff _ _).trans (and_iff_left (native_blind φ)),
    (original_iff _ _).trans (and_iff_left (native_blind φ))⟩

end
end Elevator.Battery.Panel
#print axioms Elevator.Battery.Panel.separation
#print axioms Elevator.Battery.Panel.release
#print axioms Elevator.Battery.Panel.fast
#print axioms Elevator.Battery.Panel.true_source
