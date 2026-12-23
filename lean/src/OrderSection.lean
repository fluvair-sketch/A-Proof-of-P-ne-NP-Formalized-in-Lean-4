import OrderResult

/-! In the final marker format the canonical section over a positive
base solution is itself a valid ordinary word. The K15 reference
is read from that word, never from a hidden input or a missing bit. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open scoped Classical
noncomputable section

def give (d : Bool) (z w : W) := [d,true] ++ (liftWord z w).drop 2
def make (d : Bool) (u : W) := give d (pairFst u) (pairSnd u)
def solve (d : Bool) (z : W) := give d z (Shores.payload (LiftAnswers.solve z))

theorem given (d : Bool) : make d∈FP ∧ solve d∈FP := by
  have f := Cobham.appendFn_mem_FP (constFn_mem_FP [d,true])
    (drop_mem_FP produce_fp (UnaryFn.const 2))
  have h : make d∈FP := f
  refine ⟨h,?_⟩
  have u := mem_FP_pair id_mem_FP (mem_FP_comp LiftAnswers.solve_fp Shape.payload_fp)
  exact mem_FP_of_eq (mem_FP_comp u h) fun z => by
    simp only [Function.comp_apply,make,solve,id_eq,pairFst_pair,pairSnd_pair]

theorem format (d : Bool) (z w : W) :
    Assignment.get (give d z w)=reflect d (Assignment.get (liftWord z w)) ∧
    (give d z w).length=(liftWord z w).length ∧
    forget z (give d z w)=forget z (liftWord z w) ∧ Spot.wire (give d z w)=false := by
  have h : cut z=(cut z-3)+3 := by have := spacer z;omega
  let t := List.replicate (cut z-3) false++w
  have e : liftWord z w=false::false::false::t := by
    rw [liftWord,h,List.replicate_succ,List.replicate_succ,List.replicate_succ];rfl
  have f : give d z w=d::true::false::t := by rw [give,e];rfl
  rw [f,e]
  refine ⟨?_,rfl,?_,rfl⟩
  · funext i
    rcases i with _|_|i
    · cases d <;> simp [reflect,flipAt,Assignment.get]
    · simp [reflect,flipAt,Assignment.get]
    rw [keep _ _ _ (by omega)];rfl
  rw [forget,forget,h];rfl

theorem right (d : Bool) {z w : W} (p : ThreeSAT.Witness (Elevator.Middle.rightBoard z) w) :
    ThreeSAT.Witness (code d z) (give d z w) ∧
    forget z (give d z w)=w ∧ (∃! v, k15 (give d z w) v) := by
  obtain ⟨a,b,c,k⟩ := format d z w
  obtain ⟨q,t⟩ := goes true p
  have v : ThreeSAT.Witness (old d z).encode (liftWord z w) := by
    cases d
    · exact q
    have e := (same_answer true z _).mpr q
    rw [(same_projection_word _ _ _).2] at e
    exact e
  have h : (old d z).Is3CNF := by cases d;exact shape _ _;exact typed _
  obtain ⟨m,r⟩ := (Inside.Channel.truth h _).mp v
  refine ⟨(Inside.Channel.truth (exact _ _) _).mpr ⟨?_,?_⟩,c.trans t,?_⟩
  · rw [b]
    exact m.trans_eq (capacity d z)
  · rw [←CNF.evalTotal_get_internal,a,translation];exact r
  exact (K15Board.copier _ _ _).mpr ⟨k.symm,rfl⟩

theorem solves (d : Bool) (z : W) :
    ThreeSAT.Witness (code d z) (solve d z) ↔ Elevator.Middle.asks z := by
  refine ⟨fun t => (answers d z).mp ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,t⟩),?_⟩
  intro h
  exact (right d ((Thread.answer (LiftAnswers.selected z)).2.mpr
    ((Elevator.Middle.answer z).mpr h))).1

theorem actual_reference (w : W) (d : Bool) :
    let z := Free.board w
    ThreeSAT.Witness (code d z) (give d z []) ∧
    ThreeSAT.Witness (code d z) ticket ∧
    project z (Assignment.get (give d z []))=Chambers.zero ∧
    project z (Assignment.get ticket)=Chambers.zero ∧
    (∃! v, k15 (give d z []) v) ∧
    ¬∃ v, K15Board.cut (Spot.wire (give d z [])) (Spot.wire ticket) (Spot.wire ticket) v := by
  let z := Free.board w
  obtain ⟨p,q,r⟩ := right d (positive false (Free.code w)).1
  refine ⟨p,(output _ _).1,?_,zero_projection (w:=w) (i:=0) (by omega),r,?_⟩
  · rw [←removed];exact congrArg Assignment.get q
  change ¬∃ v, K15Board.cut (Spot.wire (give d z [])) _ _ v
  rw [(format d z []).2.2.2]
  exact (output d w).2

end
end KnotRoundTrip.Next.Spot.Ordered
