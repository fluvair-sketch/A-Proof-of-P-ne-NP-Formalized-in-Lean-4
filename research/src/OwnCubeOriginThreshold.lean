import OwnCubeOriginSteps

/-! Consequence for real observation and for a transported ring.
The old mandatory count alone misses the independent initial
classes. Every witness for a two-row exchange must pay for these
classes on the same native page. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Feedback.Native (chooses)
variable {p : Bits} {B T : Finset Bits} {I : Type} [Fintype I] {g : I → Bits}
    {m t n w : ℕ} {L : List Bits} {A : TM m} {D R : Bits → Bits} {U : ℕ → ℕ}

def floor (p : Bits) (t : ℕ) := (forcedSet p).card+(t^2+1)

theorem Classes.horizon (h : Classes p g) (valid : p∈Shore.dom)
    (no : p∉Shore.Q) (typed : B⊆Checks p)
    (room : B.card+n<(forcedSet p).card+Fintype.card I) :
    Observation.All p B n := by
  apply (all_iff typed).mpr
  intro K core
  have le := h.size_bound valid no core
  have up := Finset.card_le_card (show K⊆B∪(K\B) from by
    intro r a
    by_cases b : r∈B
    · exact Finset.mem_union_left _ b
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨a,b⟩))
  have limit := up.trans (Finset.card_union_le ..)
  omega

theorem Classes.edge_cost (h : Classes p g) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    {r z : Bits} (e : Turn.Edge p B r z) :
    (forcedSet p).card+Fintype.card I≤B.card+2 := by
  obtain ⟨K,core,eq⟩ := e
  have inc : K⊆insert r (insert z B) := by
    intro a m
    by_cases old : a∈B
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem old)
    have pair : a∈K\B := Finset.mem_sdiff.mpr ⟨m,old⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at pair
    simp only [Finset.mem_insert]
    exact pair.imp_right Or.inl
  have size := (h.size_bound valid no core).trans (Finset.card_le_card inc)
  have l := Finset.card_insert_le r (insert z B)
  have d := Finset.card_insert_le z B
  omega

theorem Classes.lift_cost (h : Classes p g) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (cycle : Feedback.Native.Ring w D R) (name : Feedback.Atom (Fin w) → Bits)
    (lift : Turn.Lift cycle name p B) :
    (forcedSet p).card+Fintype.card I≤B.card+2 :=
  h.edge_cost valid no (lift.across 0 (Nat.zero_le _))

theorem Classes.real_cost (h : Classes p g) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (pick : chooses D) (run : A.ComputesInTime D U) (done : Finished A D p L t)
    (skip : unread A p L t) :
    (forcedSet p).card+Fintype.card I≤(observed A p L t).card+1 := by
  obtain ⟨_,core⟩ := core_exists valid no
  exact (near pick run done core skip).count _ (fun _ k => h.size_bound valid no k)

theorem Classes.price (h : Classes p g) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (pick : chooses D) (run : A.ComputesInTime D U) (done : Finished A D p L t)
    {S R : List Bits} {z : Bits} (eq : L=S++z::R)
    (early : S.toFinset.card+1<(forcedSet p).card+Fintype.card I) :
    2*p.length+5+2*L.length+S.length*Shore.width p<t := by
  obtain ⟨_,core⟩ := core_exists valid no
  exact elapsed pick run done core eq fun _ a => early.trans_le (h.size_bound valid no a)

theorem Classes.gap_cost (h : Classes p g) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (fixed : B⊆forcedSet p) (gap : Gap p B n) :
    (forcedSet p).card+Fintype.card I<B.card+n ∧
    ∀ T, Core p T → (forcedSet p).card+Fintype.card I+2≤T.card := by
  obtain ⟨K,core⟩ := core_exists valid no
  obtain ⟨f,sel⟩ := h.select core
  obtain ⟨_,size,rep⟩ := selected h valid no core sel fixed
  have high : (availableRows p B f).card < n :=
    lt_of_not_ge (fun le => rep.no_gap le gap)
  refine ⟨by omega,fun T k => ?_⟩
  have left := (all_iff (fixed.trans (forced_checks p))).mp gap.1 _ k
  have eq := Finset.card_sdiff_add_card_eq_card (fixed.trans (all_cores k))
  omega

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.horizon
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.lift_cost
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.real_cost
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.gap_cost
