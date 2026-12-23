import OwnCubePressPublic

/-! The event jump itself needs only the public request. Reading
a chosen cell at either side of the event additionally takes the
signed column to read. That reader does not receive the group,
the clock, the code archive, or a lookup table. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open Bundle (Record Process)
open Port (Board)
variable {p : Bits} {n E j l : ℕ} {m : Machines} {q : Process m}
    {A : TM j} {B : Board E} (s : Supply) (dir : Bool)

def event (u : Bits) := rowOpen s dir false u ∧ ¬rowOpen s dir true u
def sample (strict : Bool) (u : Bits) :=
  observe s dir (decide (¬rowOpen s dir strict (pairFst u))) (pairFst (pairFst u))
    (pairFst (pairSnd (pairFst u))++pairSnd u)

theorem event_fp : FPPred (event s dir) :=
  (row_fp s dir false).and (row_fp s dir true).not

theorem sample_fp (strict : Bool) : FPPred (fun u => sample s dir strict u=true) := by
  have m := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have current := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP
  have code := mem_FP_pair m (Cobham.appendFn_mem_FP current pairSnd_mem_FP)
  have test (b) := (poly s dir b).comp code
  have choice := (row_fp s dir strict).comp pairFst_mem_FP
  refine ((choice.and (test false)).or (choice.not.and (test true))).of_iff fun u => ?_
  by_cases h : rowOpen s dir strict (pairFst u) <;>
    simp [sample,Function.comp_apply,h]

theorem event_iff (P : Pairs p n) (z : Bits) (x y : Input n) :
    event s dir (ask P z x y) ↔ x=y := by
  have test : observe s dir true (pairFst (ask P z x y))
      (pairFst (pairSnd (ask P z x y))++pairSnd (pairSnd (ask P z x y)))=true ↔ x=y := by
    simp only [ask,pairFst_pair,pairSnd_pair]
    exact locked_bit s P z x y dir
  simp only [event,rowOpen,reaches_iff,Ne,test,Bool.false_eq_true,false_implies,
    and_true,true_implies]
  by_cases eq : x=y
  · subst y;simp
  simp [eq]

variable {r : Record q A l B} {f : Slot E → Input n}
theorem sampled (P : Pairs p n) (z : Bits) (order : Sorted r f)
    (inj : Function.Injective f) (i a k : Slot E) (strict : Bool) :
    let t := r.clock a+1+strict.toNat
    let askAt := pair (ask P z (f i) (f a)) (check (f k))
    sectionPlane s P z f (opened r t) dir i k =
      if sample s dir strict askAt then 1 else 0 := by
  have h := actual s dir P z order inj i a strict
  simp only [sectionPlane,Matrix.of_apply,plane,sample,pairFst_pair,pairSnd_pair,h]
  simp [ask,queryWord]

theorem public_jump (P : Pairs p n) {z : Bits} (yes : z∈SAT.language)
    (order : Sorted r f) (inj : Function.Injective f) (i a k : Slot E) (away : k≠a) :
    let u := ask P z (f i) (f a)
    let w := pair u (check (f k))
    (event s dir u ↔ i=a) ∧
    (sample s dir false w=true ∧ sample s dir true w≠true ↔ event s dir u) := by
  have view (strict) : sample s dir strict (pair (ask P z (f i) (f a)) (check (f k)))=true ↔
      i∈opened r (r.clock a+1+strict.toNat) ∨ i=k := by
    have e := (sampled s dir P z order inj i a k strict).symm
    rw [observed s P z f _ dir inj yes] at e
    simp only [mask,Matrix.of_apply] at e
    split at e <;> rename_i h <;> split at e <;> rename_i t <;>
      first | exact iff_of_true h t | exact iff_of_false h t | norm_num at e
  dsimp only
  rw [event_iff,inj.eq_iff,Ne,view,view,time_iff,time_iff]
  simp only [Bool.toNat_true,Bool.toNat_false,Nat.add_zero]
  have diff : r.clock k≠r.clock a := fun eq => away (r.injective eq)
  simp only [true_and,←r.injective.eq_iff]
  omega

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.event_fp
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.sample_fp
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.event_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.sampled
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.public_jump
