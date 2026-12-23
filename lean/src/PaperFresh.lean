import PaperScreen
import BatteryRead

/-! A new K15 board made only from the middle. Every original
selector position on its header is fixed. The surviving response
is carried by a new, fixed-size pair of constraints. -/
namespace Elevator.Paper.Panel
open Complexity Complexity.SAT Middle BarrierRoundTrip
open scoped Classical
noncomputable section

def sample (s : Bool) : CNF := [[Lit.pos 0],[⟨s,0⟩]]
def regenerate (w : W) := Screen.board true (sample (signal w))

theorem sat (s : Bool) : (sample s).Satisfiable ↔ s=true := by
  constructor
  · rintro ⟨v,h⟩
    simp only [sample,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval,
      Lit.pos] at h
    generalize Assignment.get v 0=x at h
    cases s <;> cases x <;> first | rfl | contradiction
  · rintro rfl;exact ⟨[true],rfl⟩

theorem fast : regenerate∈FP := by
  apply mem_FP_of_eq ((flag_fp true).ite_mem_FP
    (constFn_mem_FP (Screen.board true (sample true)))
    (constFn_mem_FP (Screen.board true (sample false))))
  intro w
  change (if signal w=true then _ else _)=_
  rw [regenerate];cases signal w <;> rfl

theorem pin (w : W) :
    Battery.Panel.probe (regenerate w)=true := Battery.Panel.read_flag _ _

theorem common_header (w : W) :
    (regenerate w).take 756=doubleBits (Screen.front true).encode := by
  have sz : (doubleBits (Screen.front true).encode).length=756 := by
    rw [doubleBits_length]
    simp only [Screen.front,Pinned.units,Lift.unitClause,List.cons_append,List.nil_append,
      CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar]
  have e (φ : CNF) : Screen.board true φ=doubleBits (Screen.front true).encode ++
      pair (Screen.tail φ).encode [true,true] := by
    rw [Screen.board,Static.pack,Screen.fixed,CNF.encode_append]
    simp only [pair,delimit,doubleBits,List.flatMap_append,List.append_assoc];rfl
  rw [regenerate,e,List.take_left' sz]

theorem global_result (w : W) :
    regenerate w∈Circuit.closed ↔ w∈Panel.accepts := by
  simp only [regenerate,Screen.language,sat,true_and,Panel.accepts,Set.mem_ofPred_eq]

theorem shape (w : W) (u : W) (e : u.length=2) :
    Static.valid (regenerate w) u ∧
    (Circuit.twoSides (regenerate w) u ↔ signal w=true) ∧
    (Circuit.completeAt (regenerate w) u ↔ ¬signal w=true) ∧
    (Static.value (Static.base (regenerate w)) u=1 ↔ ¬signal w=true) := by
  simpa only [regenerate,sat,true_and] using Screen.table true (sample (signal w)) e

theorem continued (b : Bool) (φ : CNF) {a : W} (len : a.length=2) (t : W) :
    let w := image b φ a t
    let y := Screen.board b φ
    let y' := regenerate w
    (y∈Circuit.closed ↔ w∈Panel.accepts) ∧
    (y'∈Circuit.closed ↔ y∈Circuit.closed) ∧
    Battery.Panel.probe y'=true ∧
    (∀ u : W, u.length=2 →
       Static.valid y' u ∧
       (Circuit.completeAt y' u ↔ Circuit.completeAt y u) ∧
       (Circuit.twoSides y' u ↔ Circuit.twoSides y u) ∧
       (Static.value (Static.base y') u=1 ↔ Static.value (Static.base y) u=1) ∧
       (∀ G, Circuit.Compile G → ∀ σ, Circuit.cycle σ →
         (Circuit.splitAt G σ y' u ↔ Circuit.splitAt G σ y u))) := by
  intro w y y'
  have same := (same_task b φ len t).1
  refine ⟨same.symm,(global_result w).trans same,pin w,fun u e => ?_⟩
  have obs := shape w u e
  have src := Screen.table b φ e
  have flag : signal w=true ↔ b=true ∧ φ.Satisfiable := by
    unfold w
    rw [retained _ _ len,active,decide_eq_true_eq]
  have here := obs.2.2.1.trans ((not_congr flag).trans src.2.2.1.symm)
  exact ⟨obs.1,here,obs.2.1.trans (flag.trans src.2.1.symm),
    obs.2.2.2.trans ((not_congr flag).trans src.2.2.2.symm),
    fun _ g _ c => (Circuit.local_split g c obs.1).trans
      ((not_congr here).trans (Circuit.local_split g c src.1).symm)⟩

end
end Elevator.Paper.Panel
#print axioms Elevator.Paper.Panel.common_header
#print axioms Elevator.Paper.Panel.fast
#print axioms Elevator.Paper.Panel.continued
