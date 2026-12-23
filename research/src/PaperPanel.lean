import PaperCost
import WitnessScreenResult

/-! Joint input ((y,a),tasks). The K15 formula, the proposed address
and all request data enter the same public boundary. The only returned
object is a canonical board. There is no raw-address parameter on a
later read. The decision on this general interface is for a specified
address. Global closure is treated separately on Screen's promise. -/
namespace Elevator.Paper.Panel
open Complexity Middle BarrierRoundTrip
open scoped Classical
noncomputable section

def gate (q : W) : State :=
  (decide (Static.valid (pairFst q) (pairSnd q)),decide (q∈Circuit.mixed))
def pack (y a t : W) := pair (pair y a) t
def joint (z : W) := Paper.print (profile (gate (pairFst z)) z)

theorem material (m : State) (z : W) :
    summary (board m (pairSnd z))=profile m z := by
  let v := board m (pairSnd z)
  have a : state v=m := board_state _ _
  have b : mode v=mode z := by rw [mode,show v=board m (pairSnd z) by rfl,board,pairSnd_pair];rfl
  have c (s) : col s v=col s z := by simp only [col,v,board,pairSnd_pair]
  have w (t : Bool) : allow (summary v).2.1 t=allow (profile m z).2.1 t := by
    apply Bool.eq_iff_iff.mpr
    rw [summary,bits,bits]
    simp only [viable,Middle.size,taskAt,a,b,c]
  change summary v=_
  refine Prod.ext a (Prod.ext (Prod.ext (w false) (w true)) (Bool.eq_iff_iff.mpr ?_))
  rw [summary,third,third,a,b]

theorem stage (z : W) :
    normal (board (gate (pairFst z)) (pairSnd z))=joint z :=
  congrArg Paper.print (material _ z)

theorem readout (z : W) : state (joint z)=gate (pairFst z) := (format _).1

theorem sealed (y a t : W) :
    joint (pack y a t) = normal (board (gate (pair y a)) t) := by
  rw [←stage,pack,pairFst_pair,pairSnd_pair]

theorem size18 (z : W) : (joint z).length=18 := Paper.size18 _

theorem yes (q t : W) : allow (state (joint (pair q t))) true=true ↔ q∈Circuit.mixed := by
  rw [readout,pairFst_pair];simp only [allow,gate,ite_true,decide_eq_true_eq]

theorem bit (z : W) : allow (state (joint z)) false=true ↔
    Static.valid (pairFst (pairFst z)) (pairSnd (pairFst z)) := by
  rw [readout];simp [allow,gate]

theorem held {y a : W} (v : Static.valid y a) : gate (pair y a)=Circuit.support y a := by
  have test (b : Bool) : allow (gate (pair y a)) b=true ↔ Circuit.seen y a b := by
    cases b with
    | false =>
      refine iff_of_true ?_ (Circuit.base_seen v)
      simp [gate,allow,pairFst_pair,pairSnd_pair,v]
    | true =>
      have e : Circuit.twoSides y a ↔ Circuit.seen y a true :=
        ⟨fun h => h true,fun p b => by cases b;exact Circuit.base_seen v;exact p⟩
      simp only [gate,allow,ite_true,decide_eq_true_eq,Circuit.mixed,Set.mem_ofPred_eq,
        pairFst_pair,pairSnd_pair,and_iff_right v,e]
  have eq (b) := Bool.eq_iff_iff.mpr ((test b).trans (Circuit.bit y a b).symm)
  exact Prod.ext (eq false) (eq true)

theorem orbit {y a : W} (v : Static.valid y a) (t : W) :
    let w := joint (pack y a t)
    state w=Circuit.support y a ∧
    (Circuit.completeAt y a ↔ state w = Middle.one false) ∧
    (∀ d, allow (state w) d=true ↔ Circuit.seen y a d) ∧
    ∀ d xs, responds (summary w) d xs ↔
      viable (Circuit.support y a) (pack y a t) d ∧
        ∀ s∈xs, Paper.row (Circuit.support y a) (mode (pack y a t)) d s := by
  intro w
  have h : state w=Circuit.support y a := by rw [show w=joint (pack y a t) from rfl,
    readout,pack,pairFst_pair,held v]
  refine ⟨h,by rw [h];exact (Circuit.at_address v).2.1,
    fun d => by rw [h];exact Circuit.bit _ _ _,fun d xs => ?_⟩
  have g : gate (pairFst (pack y a t))=Circuit.support y a := by rw [pack,pairFst_pair,held v]
  unfold w joint
  rw [restore (legal _ _),factor,g]

theorem cost : joint∈FP ↔ P=NP := by
  constructor
  · intro fp
    have endTest : FPPred (fun z => z∈Circuit.mixed) := by
      have p := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fp
      exact ((flag_fp true).comp p).of_iff (fun z => yes z [])
    exact Circuit.hardest.1.2.P_eq_NP_of_mem_P (FPPred.mem_P endTest)
  · intro eq
    have A := Static.valid_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    have B : FPPred (fun q => q∈Circuit.mixed) :=
      exists_decisionFn_of_mem_P (eq.symm ▸ Circuit.mixed_upper)
    have u := board_fp A (B.comp pairFst_mem_FP) pairSnd_mem_FP
    exact mem_FP_of_eq (mem_FP_comp u normal_fp) stage

end
end Elevator.Paper.Panel
#print axioms Elevator.Paper.Panel.orbit
#print axioms Elevator.Paper.Panel.cost
