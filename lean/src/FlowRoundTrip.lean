import FlowWhole
import OrderTensor

/-! A literal discrete endomorphism of ONE solution space. It is
defined by the visible projection followed by its public section.
It is uniform FP, fixes that section pointwise and is idempotent.
On chart A it need not be homotopic to the identity, even on the
fiber over zero. Both roles of "return" are now explicit. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (best)
open scoped Classical
noncomputable section

def returnWord (d : Bool) (z w : W) := give d z (forget z w)
def clocked (d : Bool) (u : W) := returnWord d (pairFst u) (pairSnd u)

theorem polynomial (d : Bool) : clocked d∈FP := by
  have f := mem_FP_comp (mem_FP_pair pairFst_mem_FP recover_fp) (given d).1
  refine mem_FP_of_eq f fun x => ?_
  simp only [Function.comp_apply,make,pairFst_pair,pairSnd_pair,recover,clocked,returnWord]

theorem inverse {d : Bool} {z w : W} (p : ThreeSAT.Witness (code d z) w) :
    ThreeSAT.Witness (Elevator.Middle.rightBoard z) (forget z w) := by
  have v := ((Inside.Channel.truth (exact _ _) _).mp p).2
  have m := ((eval d z (Assignment.get w)).mp v).2
  rw [rest,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    TapeCuts.eval_shift,TapeCuts.eval_shift] at m
  refine ⟨⟨_,rfl,List.length_take_le _ _,?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (Elevator.Middle.valid _)⟩
  rw [←CNF.evalTotal_get_internal,removed];exact (Chambers.full m.1.2).2

theorem action {d : Bool} {z w : W} (p : ThreeSAT.Witness (code d z) w) :
    let r := returnWord d z w
    ThreeSAT.Witness (code d z) r ∧ forget z r=forget z w ∧
    returnWord d z r=r ∧ Spot.wire r=false ∧ (∃! v, k15 r v) := by
  obtain ⟨a,b,c⟩ := right d (inverse p)
  exact ⟨a,b,congrArg (give d z) b,(format _ _ _).2.2.2,c⟩

theorem pointwise {d : Bool} {z w : W} (p : ThreeSAT.Witness (Elevator.Middle.rightBoard z) w) :
    returnWord d z (give d z w)=give d z w := congrArg (give d z) (right d p).2.1

/-- Fixed width convention. This is exactly the retraction used
in the geometric definition, on the actual output of the program. -/
theorem geometric (d : Bool) (z w : W) :
    Chambers.Geo.draw (Assignment.get (returnWord d z w))=
      sectionPoint d z (proj z (Chambers.Geo.draw (Assignment.get w))) := by
  have lift (u : W) : Chambers.Geo.draw (write z (Assignment.get u)) =
      put z (Chambers.Geo.draw (Assignment.get u)) := by
    funext i
    by_cases h : i<cut z <;> simp [Chambers.Geo.draw,put,write,h]
  rw [returnWord,(format _ _ _).1,prepended,sectionPoint,vertices,←removed,
    ←lift,draw_map]

theorem two_returns (w : W) :
    let z := Free.board w
    (∀ d, clocked d∈FP ∧ ThreeSAT.Witness (code d z) ticket ∧
      ThreeSAT.Witness (code d z) (returnWord d z ticket) ∧
      forget z (returnWord d z ticket)=forget z ticket ∧
      returnWord d z (returnWord d z ticket)=returnWord d z ticket ∧
      Spot.wire (returnWord d z ticket)=false ∧ Spot.wire ticket=true) ∧
    ¬shrinks false z ∧ shrinks true z := by
  have q := Free.yes w
  exact ⟨fun d => by
    have p := (output d w).1
    obtain ⟨a,b,c,e,_⟩ := action p
    exact ⟨polynomial d,p,a,b,c,e,rfl⟩,
    fun h => (deformation _).1.mp h q,(deformation _).2⟩

/-- P⊆NP supplies language membership. Even with a concrete
polynomial projection AND a polynomial section, the implication to
a deformation of the very same A-space fails. -/
theorem inclusion :
    Elevator.Middle.language∈P ∧ Elevator.Middle.language∈NP ∧
    (∀ d, code d∈FP ∧ make d∈FP ∧ solve d∈FP ∧ clocked d∈FP) ∧
    (∀ d z, code d z∈ThreeSAT.language ↔ Elevator.Middle.asks z) ∧
    (∀ w, ¬shrinks false (Free.board w)) :=
  ⟨Elevator.Middle.in_P,P_subset_NP Elevator.Middle.in_P,
    fun d => ⟨quick d,(given d).1,(given d).2,polynomial d⟩,
    answers,fun w => (two_returns w).2.1⟩

end
end KnotRoundTrip.Next.Spot.Ordered
