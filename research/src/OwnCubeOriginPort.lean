import OwnCubeOriginImplicit

/-! A two-row suffix in place of a full facet. The border is
computed from the actual serialized request. The reported bit
is charged at its physical location. The machine does not get i
as an extra input. -/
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

open Feedback.Native (pack)
open Needle (sim Probe Memory offset)
open Pairs (Input Read)
namespace Query
variable {p : Bits} {n k r : ℕ} {H : Bits → Bits} {T : Finset Bits}
    (P : Pairs p n) (x y : Input n) (i j : Fin n)
    {M : TM k} {U : ℕ → ℕ}

def payload := Inspect.part (P.first x++[P.row i false,P.row i true])
def startAt (n : ℕ) := 2*(n+2)+2
def cutAt (p : Bits) (n : ℕ) := startAt n+n*Shore.width p

theorem layout :
    payload P x i=Inspect.front (n+2) (P.first x)++[P.row i false,P.row i true].flatten := by
  rw [payload,Inspect.part,pair,List.length_append,P.size,List.flatten_append,Inspect.front,
    List.append_assoc]
  rfl

theorem span : (Inspect.front (n+2) (P.first x)).length=cutAt p n := by
  rw [Inspect.front,List.length_append,delimit_length,List.length_replicate,
    Inspect.flat (P.typed x),P.size]
  rfl

theorem common (u : ℕ) (low : u<cutAt p n) : (payload P x i)[u]?=(payload P x j)[u]? := by
  have small := low.trans_eq (span P x).symm
  rw [layout,layout,List.getElem?_append_left small,List.getElem?_append_left small]

theorem ending (u : ℕ) (high : cutAt p n≤u) : (payload P x i)[u]?=(payload P y i)[u]? := by
  rw [layout,layout,List.getElem?_append_right ((span P x).trans_le high),
    List.getElem?_append_right ((span P y).trans_le high),span,span]

theorem location {l : ℕ} (diff : (payload P x i)[l]?≠(payload P y i)[l]?) :
    startAt n≤l := by
  by_contra! small
  have le : l<(delimit (List.replicate (n+2) true)).length := by
    rw [delimit_length,List.length_replicate];exact small
  apply diff
  rw [layout,layout,Inspect.front,Inspect.front,List.append_assoc,List.append_assoc,
    List.getElem?_append_left le,List.getElem?_append_left le]

theorem split (le : r≤n) (x : Input n) (i : Fin n) :
    ∃ a : Bits, a.length=startAt n+r*Shore.width p ∧
      payload P x i=a++((P.first x).drop r).flatten++[P.row i false,P.row i true].flatten := by
  let L := (P.first x).take r
  have typed : Feedback.Native.widthOK p L :=
    fun _ m => P.typed x _ (List.mem_of_mem_take m)
  refine ⟨Inspect.front (n+2) L,?_,?_⟩
  · rw [Inspect.front,List.length_append,delimit_length,List.length_replicate,Inspect.flat typed]
    have sz : L.length=r := by rw [show L=(P.first x).take r from rfl,List.length_take,
      P.size,min_eq_left le]
    rw [sz];rfl
  rw [layout,Inspect.front,Inspect.front,List.append_assoc _ L.flatten,←List.flatten_append]
  unfold L
  rw [List.take_append_drop]

theorem changed (le : r≤n) (x y : Input r) (i : Fin n) {l : ℕ}
    (diff : (payload P (Pairs.extend n x) i)[l]?≠(payload P (Pairs.extend n y) i)[l]?) :
    l<startAt n+r*Shore.width p := by
  obtain ⟨a,sa,ea⟩ := split P le (Pairs.extend n x) i
  obtain ⟨b,sb,eb⟩ := split P le (Pairs.extend n y) i
  by_contra! high
  apply diff
  rw [ea,eb,P.tail_eq x y,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (sa.trans_le high),List.getElem?_append_right (sb.trans_le high),sa,sb]

theorem halt (run : M.ComputesInTime H U) :
    ∃ t, (sim M p).answer (payload P x i) t=some (result P x i H) := by
  obtain ⟨v,t,_,path,h,yes⟩ := run (ask P x i)
  exact ⟨t,Needle.at_halt M p path h yes⟩

structure Boundary (P : Pairs p n) (M : TM k) where
  clock : Input n → ℕ
  record : Input n → Memory M
  first : ∀ x i, History.First (sim M p) (payload P x i) (cutAt p n) (clock x)
  known : ∀ x i, (sim M p).state (payload P x i) (clock x)=record x

theorem enter (valid : p∈Shore.dom) (no : p∉Shore.Q) (gives : Gives H)
    (run : M.ComputesInTime H U) (high : 2≤n) : Nonempty (Boundary P M) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have separate (z) : result P z a H≠result P z b H := fun eq =>
    (by simp [a,b] : a≠b) (different P z z a b valid no gives eq).1
  have reach (z : Input n) : ∃ s, History.First (sim M p) (payload P z a) (cutAt p n) s := by
    obtain ⟨_,l⟩ := halt P z a run
    obtain ⟨_,r⟩ := halt P z b run
    exact History.first_exists (common P z a b) l r (separate z)
  choose t first using reach
  have atAll (z i) := History.same_first (first z) (y:=payload P z i) (common P z a i)
  exact ⟨⟨t,fun z => (sim M p).state (payload P z a) (t z),
    fun z i => (atAll z i).1,fun z i => (atAll z i).2.symm⟩⟩

end Query

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.layout
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.changed
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.enter
