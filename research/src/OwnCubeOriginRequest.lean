import OwnCubeOriginJoint

/-! An auxiliary two-row request on the original serialization.
Only the prefix consists of requirements. The last two rows name
the alternatives. No list of a core or of mandatory rows occurs
in this input. The interface is distinct from deciding Q(p). -/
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

open Bundle (page count data line page_pack line_pack count_pack)
open Feedback.Native (pack agrees widthOK)
open BarrierRoundTrip
open NativeSafety
namespace Query
variable {p a b : Bits} {S : List Bits} {F : Bits → Bits}

def request (p : Bits) (S : List Bits) (a b : Bits) := pack p (S++[a,b])
def size (u : Bits) := Bundle.count u-2
def left (F : Bits → Bits) (u : Bits) := F (pair (page u) (line u (size u)))
def right (F : Bits → Bits) (u : Bits) := F (pair (page u) (line u (size u+1)))

def previous (u : Bits) :=
  pair (page u) (pair (List.replicate (size u) true)
    ((data u).take (size u*Shore.width (page u))))

def pick (F : Bits → Bits) (u : Bits) :=
  if pair (previous u) (left F u)∈Feedback.Native.body then left F u else right F u

def Gives (D : Bits → Bits) := ∀ p∈Shore.dom, p∉Shore.Q → ∀ S, widthOK p S →
  ∀ a∈forcedSet p, ∀ b∈forcedSet p, (a∉S ∨ b∉S) →
    let c := D (request p S a b)
    agrees p c S ∧ Fault p c (if a∈S then b else a)

theorem cheap (fp : F∈FP) : pick F∈FP := by
  have n : UnaryFn size := (UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)).sub
    (UnaryFn.const 2)
  have w : UnaryFn (fun u => Shore.width (page u)) :=
    (uniformCompactRowLength_unary 2).comp pairFst_mem_FP
  have flat : data∈FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have old : previous∈FP := mem_FP_pair pairFst_mem_FP
    (mem_FP_pair (n.replicate_mem_FP true) (take_mem_FP flat (n.mul w)))
  have get {I : Bits → ℕ} (i : UnaryFn I) : (fun z => F (pair (page z) (line z (I z))))∈FP :=
    mem_FP_comp (mem_FP_pair pairFst_mem_FP (take_mem_FP (drop_mem_FP flat (i.mul w)) w)) fp
  have l : left F∈FP := get n
  have r : right F∈FP := get (n.add (UnaryFn.const 1))
  have test : FPPred (fun z => z∈Feedback.Native.body) :=
    exists_decisionFn_of_mem_P Feedback.Native.cheap
  exact (test.comp (mem_FP_pair old l)).ite_mem_FP l r

theorem previous_eq (typed : widthOK p S) (a b : Bits) :
    previous (request p S a b)=pack p S := by
  have n : size (request p S a b)=S.length := by
    simp [size,request,count_pack]
  rw [previous,n,request,page_pack,data,pack,pairSnd_pair,pairSnd_pair,List.flatten_append,
    List.take_left' (Inspect.flat typed)]
  rfl

theorem printed (F : Bits → Bits) (typed : widthOK p S)
    (wa : a.length=Shore.width p) (wb : b.length=Shore.width p) :
    pick F (request p S a b)=
      if agrees p (F (pair p a)) S then F (pair p a) else F (pair p b) := by
  have all : widthOK p (S++[a,b]) := by
    intro r m
    simp at m
    rcases m with old|rfl|rfl
    · exact typed r old
    · exact wa
    exact wb
  have n : size (request p S a b)=S.length := by simp [size,request,count_pack]
  have one : line (request p S a b) S.length=a := by
    rw [request,line_pack all (by simp),List.getElem_append_right le_rfl]
    simp
  have two : line (request p S a b) (S.length+1)=b := by
    rw [request,line_pack all (by simp),List.getElem_append_right (Nat.le_succ _)]
    simp
  have eq : page (request p S a b)=p := page_pack _ _
  simp only [pick,previous_eq typed,left,right,n,one,two,eq,Feedback.Native.check typed]

theorem gives (f : Implicit.ForEach F) : Gives (pick F) := by
  intro p valid no S typed a first b second untested
  have fa := f p a ((mandatory_iff valid no).mp (member.mp first))
  have fb := f p b ((mandatory_iff valid no).mp (member.mp second))
  dsimp only
  rw [printed F typed fa.2.1 fb.2.1]
  by_cases m : a∈S
  · have bad : ¬agrees p (F (pair p a)) S := fun law =>
      (fa.2.2 _ fa.2.1).mpr rfl (law.2 _ m)
    rw [ite_eq_right bad,ite_eq_left m]
    exact ⟨⟨fb.1,fun r g => (fb.pass valid r).mpr
      (fun eq => untested.resolve_left (not_not.mpr m) (eq ▸ g))⟩,fb⟩
  have ok : agrees p (F (pair p a)) S :=
    ⟨fa.1,fun r g => (fa.pass valid r).mpr (fun eq => m (eq ▸ g))⟩
  rw [ite_eq_left ok,ite_eq_right m]
  exact ⟨ok,fa⟩

theorem same_machine (m : Machines) :
    pick m.F∈FP ∧ Gives (pick m.F) := ⟨cheap m.repr,gives m.allCases⟩

end Query

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.cheap
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.gives
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.same_machine
