import OwnCubePressFourSeam

/-! Carry the exact original comparison fibre through an FP front
stage. The public word contains Fourth.middle and the fixed
comparison template, independent of the SAT word. The request is
the old queryWord byte for byte; the original SAT board and the two
decoded labels are not arguments of the second stage. -/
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

namespace Shared.Four
open PNP.Transfer (Reader)
variable {n E : ℕ} {p : Bits} {reader : Reader} (P : Pairs p n) (z : Bits)

def package (v : Bits) := pair (Fourth.middle v) (IndexSAT.formula P).encode

def token (reader : Reader) (g : Bool) (w : Bits) :=
  if g then label false true else
    if reader.answers (pairSnd (pairFst w)) (pairSnd w) then
      label false false else label true false

def ticket (reader : Reader) (dir g : Bool) (w : Bits) :=
  pair (output dir (pairFst (pairFst w))) (token reader g w)

theorem pack_fp : package P∈FP :=
  mem_FP_pair Fourth.first_fp (constFn_mem_FP _)

theorem uniform (reader : Reader) (dir g : Bool) : ticket reader dir g∈FP := by
  have a := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have board := mem_FP_comp a (printed dir).1
  have inside := mem_FP_pair (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  have bit : FPPred (fun w => reader.answers (pairSnd (pairFst w)) (pairSnd w)=true) :=
    (FixedTests.read reader.level (fun v => reader.decode v=true)).comp inside
  have tail : token reader g∈FP := by
    cases g
    · exact bit.ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)
    exact constFn_mem_FP _
  exact mem_FP_pair board tail

def permission (reader : Reader) (dir : Bool) (m w : Bits) (g : Bool) :=
  ticket reader dir g (pair m w)∈PNP.PrefixLanguage.language

theorem actual (control : IndexSAT.Handles reader) (dir : Bool) (x y : Input n) :
    permission reader dir (package P z) (queryWord P x y)=fibre (middle P z) (queryWord P x y) := by
  obtain ⟨left,right⟩ := actual_fibre P z x y
  have test := (control P (queryWord P x y)).trans (IndexSAT.test_all P x y)
  funext g
  apply propext
  simp only [permission,ticket,PNP.PrefixLanguage.language,mem_pairLang_pair,token,package,
    pairFst_pair,pairSnd_pair]
  cases g
  · rw [left]
    simp only [Bool.false_eq_true,ite_false,test]
    split <;> simp_all [allowed]
  rw [right];simp [allowed]

def answer (s : Supply) (reader : Reader) (dir g : Bool) (w : Bits) :=
  let x := ticket reader dir g w
  s.reader.answers (pairFst x) (pairSnd x)

theorem answer_iff (s : Supply) (reader : Reader) (dir g : Bool) (m w : Bits) :
    answer s reader dir g (pair m w)=true ↔ permission reader dir m w g := by
  simp only [answer,permission,ticket,pairFst_pair,pairSnd_pair,
    PNP.PrefixLanguage.language,mem_pairLang_pair]
  exact s.correct _ _

def read (s : Supply) (reader : Reader) (dir lock : Bool) (u : Bits) :=
  answer s reader dir false u || (!lock && answer s reader dir true u)

theorem read_fp (s : Supply) (reader : Reader) (dir lock : Bool) :
    FPPred (fun u => read s reader dir lock u=true) := by
  have yes (g) : FPPred (fun u => answer s reader dir g u=true) := by
    have fp := uniform reader dir g
    have pair := mem_FP_pair (mem_FP_comp fp pairFst_mem_FP) (mem_FP_comp fp pairSnd_mem_FP)
    exact (FixedTests.read s.reader.level (fun v => s.reader.decode v=true)).comp pair
  exact ((yes false).or ((FPPred.const ((!lock)=true)).and (yes true))).of_iff
    (fun _ => by simp only [read,Bool.or_eq_true,Bool.and_eq_true])

theorem same_answer (control : IndexSAT.Handles reader) (s : Supply)
    (dir dir' lock : Bool) (x y : Input n) :
    read s reader dir lock (pair (package P z) (queryWord P x y))=
      observe s dir' lock (middle P z) (queryWord P x y) := by
  apply Bool.eq_iff_iff.mpr
  obtain ⟨zero,one⟩ := actual_fibre P z x y
  rw [read,Bool.or_eq_true,Bool.and_eq_true,answer_iff,answer_iff,actual P z control,
    zero,one]
  cases lock
  · rw [free_bit];simp
  rw [locked_bit];simp

end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.pack_fp
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.uniform
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.actual
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.read_fp
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.same_answer
