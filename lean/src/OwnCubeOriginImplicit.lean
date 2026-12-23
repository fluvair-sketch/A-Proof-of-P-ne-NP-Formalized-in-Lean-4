import OwnCubeOriginRequest

/-! One fixed FP program answers the two-row requests without
seeing a core. Every correct answer supplies the omitted-face
solution simultaneously for every minimal core of the page. -/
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

open Feedback.Native (pack chooses widthOK defend)
namespace Query
variable {p : Bits} {n : ℕ} {F H R : Bits → Bits} {T : Finset Bits}
    (P : Pairs p n) (x y : Pairs.Input n) (i j : Fin n)

def ask := request p (P.first x) (P.row i false) (P.row i true)
def result (H : Bits → Bits) := H (ask P x i)

theorem typed : widthOK p (P.first x++[P.row i false,P.row i true]) := by
  intro r m
  simp at m
  rcases m with old|rfl|rfl
  · exact P.typed x r old
  · exact (member.mp (P.required i false)).1
  exact (member.mp (P.required i true)).1

theorem length : (ask P x i).length=2*p.length+4+(Shore.width p+2)*(n+2) := by
  rw [ask,request,Inspect.size (typed P x i),List.length_append,P.size]
  rfl

theorem unique_fault (valid : p∈Shore.dom) (no : p∉Shore.Q) (gives : Gives H) :
    Fault p (result P x i H) (P.row i (!(x i))) := by
  have present := P.atRow x i
  have missing := P.missing x i
  have alternative : P.row i false∉P.first x ∨ P.row i true∉P.first x := by
    cases e : x i <;> simp [e] at missing <;> first | exact .inl missing | exact .inr missing
  have got := (gives p valid no _ (P.typed x) _ (P.required i false) _ (P.required i true) alternative).2
  cases e : x i
  · rw [e] at present
    rw [ite_eq_left present] at got
    exact got
  simp only [e,Bool.not_true] at missing
  rw [ite_eq_right missing] at got
  exact got

theorem every_core (valid : p∈Shore.dom) (gives : Gives H) (core : Core p T) :
    result P x i H∈cover p (P.full x i T).toFinset := by
  have f := unique_fault P x i valid (Drop.negative core) gives
  exact ⟨f.1,fun z m => (f.pass valid z).mpr
    (((P.facet x i core).exactSet _).mp (List.mem_toFinset.mp m)).2⟩

theorem report (valid : p∈Shore.dom) (no : p∉Shore.Q) (gives : Gives H)
    (audit : Crossing.contest R) :
    defend R p (result P x i H)=P.row i (!(x i)) :=
  forced_answer valid audit (unique_fault P x i valid no gives)

theorem different (valid : p∈Shore.dom) (no : p∉Shore.Q) (gives : Gives H)
    (same : result P x i H=result P y j H) : i=j ∧ x i=y j := by
  have left := unique_fault P x i valid no gives
  have right := unique_fault P y j valid no gives
  rw [same] at left
  have eq := (right.2.2 _ left.2.1).mp ((left.2.2 _ left.2.1).mpr rfl)
  obtain ⟨e,h⟩ := P.different _ _ _ _ eq
  exact ⟨e,(by decide : ∀ u v : Bool, (!u)=(!v) → u=v) _ _ h⟩

theorem exact_signal {Y : Type} (valid : p∈Shore.dom) (core : Core p T)
    (gives : Gives H) (view : Pairs.Input n → Y) :
    (∃ f : Y → Fin n → Bits, ∀ x i, f (view x) i=result P x i H) ↔
      Function.Injective view := by
  constructor
  · rintro ⟨f,holds⟩
    exact (P.only_index core view).mp ⟨f,fun x i => by
      rw [holds];exact every_core P x i valid gives core⟩
  intro one
  let answer (x : Pairs.Input n) (i : Fin n) := result P x i H
  exact ⟨Function.extend view answer (fun _ _ => []),fun x i => by rw [one.extend_apply]⟩

theorem now_fails (valid : p∈Shore.dom) (core : Core p T)
    (gives : Gives H) (choice : chooses F) (small : Bundle.stride p<n) :
    ∃ x y i, P.now F x=P.now F y ∧ x i≠y i ∧ result P x i H≠result P y i H ∧
      (∀ K, Core p K → result P x i H∈cover p (P.full x i K).toFinset ∧
        result P y i H∈cover p (P.full y i K).toFinset ∧
        Disjoint (cover p (P.full x i K).toFinset) (cover p (P.full y i K).toFinset)) := by
  obtain ⟨x,y,i,ne,_,_,yes,_⟩ := P.split core choice small
  exact ⟨x,y,i,yes,ne,fun e => ne (different P x y i i valid (Drop.negative core) gives e).2,
    fun K g => ⟨every_core P x i valid gives g,every_core P y i valid gives g,
      P.incompatible x y i g ne⟩⟩

end Query

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.length
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.unique_fault
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.every_core
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.exact_signal
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.now_fails
