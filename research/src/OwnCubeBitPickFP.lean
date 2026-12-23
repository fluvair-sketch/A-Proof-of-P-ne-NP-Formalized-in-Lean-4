import OwnCubeCompact
import OwnCubeLock
import OwnPortProtocol

/-! A uniform single-coordinate policy for the same physical request.
The coordinate is chosen using just the two named defects. The
polynomial-time construction is relative only to the supplied FP
function. No complexity-class equality is used here. -/
namespace CoastlineQ.Own.Cube.Implicit
open Complexity Complexity.Cobham
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

def letter (v : W) (i : ℕ) := v[i]?.getD false
def pivot (x y : W) :=
  (List.range x.length).findIdx (fun i => decide (letter x i≠letter y i))

def bitPick (F : W → W) (p x y v : W) :=
  F (pair p (if letter v (pivot x y)=letter x (pivot x y) then y else x))

theorem pivot_good {x y : W} (len : x.length=y.length) (ne : x≠y) :
    pivot x y<x.length ∧ letter x (pivot x y)≠letter y (pivot x y) := by
  let hit := fun i => decide (letter x i≠letter y i)
  have exists_hit : ∃ i∈List.range x.length, hit i=true := by
    by_contra no
    apply ne
    refine List.ext_getElem len (fun i hi hj => ?_)
    by_contra diff
    apply no
    exact ⟨i,List.mem_range.mpr hi,decide_eq_true (by
      simp only [letter,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
      exact diff)⟩
  have low := List.findIdx_lt_length_of_exists (p:=hit) exists_hit
  have flag := List.findIdx_getElem (w:=low)
  rw [List.getElem_range] at flag
  rw [List.length_range] at low
  exact ⟨low,of_decide_eq_true flag⟩

theorem match_fp {X Y : W → W} {I : W → ℕ} (a : X∈FP) (b : Y∈FP) (idx : UnaryFn I) :
    FPPred (fun z => letter (X z) (I z)=letter (Y z) (I z)) :=
  (nativeStepWordEq_FP (getBit_mem_FP a idx) (getBit_mem_FP b idx)).of_iff
    (fun z => by simp only [letter,List.cons.injEq,and_true])

theorem pivot_fp {X Y : W → W} (a : X∈FP) (b : Y∈FP) :
    UnaryFn (fun z => pivot (X z) (Y z)) := by
  have tested := (match_fp (mem_FP_comp pairFst_mem_FP a)
    (mem_FP_comp pairFst_mem_FP b) UnaryFn.index).not
  apply ((UnaryFn.length a).find tested).of_eq
  intro z
  simp only [pivot,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,ne_eq]

/-- One program for all p,x,y,v, including words outside the
correctness promise. The public request format is unchanged. -/
theorem uniform_bit {F : W → W} (fp : F∈FP) :
    ∃ B∈FP, ∀ p x y v, B (request p x y v)=bitPick F p x y v := by
  let X : W → W := fun z => pairFst (pairSnd z)
  let B : W → W := fun z => pairSnd (pairSnd z)
  let Y : W → W := fun z => pairFst (B z)
  let V : W → W := fun z => pairSnd (B z)
  let K := fun z => if letter (V z) (pivot (X z) (Y z))=letter (X z) (pivot (X z) (Y z))
                    then Y z else X z
  have xx : X∈FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have bb : B∈FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have yy : Y∈FP := mem_FP_comp bb pairFst_mem_FP
  have vv : V∈FP := mem_FP_comp bb pairSnd_mem_FP
  have kk : K∈FP := (match_fp vv xx (pivot_fp xx yy)).ite_mem_FP yy xx
  refine ⟨fun z => F (pair (pairFst z) (K z)),mem_FP_comp (mem_FP_pair pairFst_mem_FP kk) fp,
    fun p x y v => ?_⟩
  simp only [request,K,X,Y,B,V,pairFst_pair,pairSnd_pair,bitPick]

variable {p x y : W} {F R : W → W} {S : List W}

theorem bit_strong (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (audit : Crossing.contest R) (left : x∈forcedSet p) (right : y∈forcedSet p)
    (ne : x≠y) (lx : x∉S) (ly : y∉S) :
    Orient.Strong p S (bitPick F p x y) (defend R p) := by
  have dist := (pivot_good ((member.mp left).1.trans (member.mp right).1.symm) ne).2
  intro v _
  let z := if letter v (pivot x y)=letter x (pivot x y) then y else x
  have found : z∈forcedSet p ∧ z≠v ∧ z∉S := by
    unfold z
    split
    · next eq =>
      exact ⟨right,fun e => dist (eq.symm.trans (congrArg (fun t => letter t _) e.symm)),ly⟩
    next eq => exact ⟨left,fun e => eq (congrArg (fun t => letter t _) e.symm),lx⟩
  have term : Fault p (bitPick F p x y v) z :=
    f p z ((mandatory_iff valid no).mp (member.mp found.1))
  rw [forced_answer valid audit term]
  have out : z∉v::S := fun h => (List.mem_cons.mp h).elim found.2.1 found.2.2
  exact ⟨⟨term.1,fun r m => (term.pass valid _).mpr (fun e => out (e ▸ m))⟩,
    term,found.1,fun m => out (List.mem_toFinset.mp m)⟩

theorem all_cores_bit (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (audit : Crossing.contest R) (left : x∈forcedSet p) (right : y∈forcedSet p)
    (ne : x≠y) :
    ∀ T, Core p T → Orient.Strong p (rest T x y) (bitPick F p x y) (defend R p) := by
  intro T core
  have face := pairFace core left right ne
  exact bit_strong f valid no audit left right ne
    (fun m => ((face.keep x).mp m).2.1 rfl) (fun m => ((face.keep y).mp m).2.2 rfl)

end
end CoastlineQ.Own.Cube.Implicit
#print axioms CoastlineQ.Own.Cube.Implicit.pivot_good
#print axioms CoastlineQ.Own.Cube.Implicit.uniform_bit
#print axioms CoastlineQ.Own.Cube.Implicit.all_cores_bit
