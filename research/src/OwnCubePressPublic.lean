import OwnCubePressMaximum

/-! A single public predicate evaluates the physical comparison
in the sorted group. It uses only the middle board, the current
word and the signed test request. No clock table or origin labels
are arguments. The complexity membership uses the original Supply. -/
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

open Saturation hiding W
open Bundle (Record Process)
open Port (Board)
variable {p : Bits} {n E j l : ℕ} {m : Machines} {q : Process m}
    {A : TM j} {B : Board E} (s : Supply) (dir : Bool)

def permits (d w : Bits) :=
  w.length=(pairSnd (pairSnd d)).length ∧
  Nat.fromBits (pairSnd (pairSnd d))≤Nat.fromBits w ∧
  observe s dir true (pairFst d) (pairFst (pairSnd d)++w)=true

def reaches (d : Bits) := ∃ w, permits s dir d w

def ask (P : Pairs p n) (z : Bits) (x y : Input n) :=
  pair (middle P z) (pair (tape P x) (check y))

theorem reaches_fp : FPPred (reaches s dir) := by
  let L : Language := {z | permits s dir (pairFst z) (pairSnd z)}
  have base := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have suffix := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have word := mem_FP_comp suffix pairFst_mem_FP
  have query := mem_FP_comp suffix pairSnd_mem_FP
  have same := FPPred.eq (UnaryFn.length pairSnd_mem_FP) (UnaryFn.length query)
  have le := Sweep.le_fp query pairSnd_mem_FP
  have out := (poly s dir true).comp (mem_FP_pair base (Cobham.appendFn_mem_FP word pairSnd_mem_FP))
  have body : L∈Complexity.P := by
    apply FPPred.mem_P
    refine (same.and (le.and out)).of_iff fun t => ?_
    simp only [L,Set.mem_ofPred_eq,permits,pairFst_pair,pairSnd_pair,Function.comp_apply]
  have yes : polyExistsLang Polynomial.X L∈Complexity.P := by
    rw [Own.Source.supply ⟨s⟩]
    exact exists_bound Polynomial.X body
  have pred : FPPred (fun u => u∈polyExistsLang Polynomial.X L) :=
    exists_decisionFn_of_mem_P yes
  refine pred.of_iff fun t => ?_
  simp only [mem_polyExistsLang,Polynomial.eval_X,L,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨w,h⟩
  rintro ⟨w,h⟩
  exact ⟨w,h.1.trans_le ((pairSnd_length_le _).trans (pairSnd_length_le _)),h⟩

theorem reaches_iff (P : Pairs p n) (z : Bits) (x y : Input n) :
    reaches s dir (ask P z x y) ↔ stamp y≤stamp x := by
  simp only [reaches,permits,ask,pairFst_pair,pairSnd_pair,len]
  constructor
  · rintro ⟨w,size,le,ok⟩
    exact le.trans ((maximum s P x dir z).2 ⟨w,size,ok,rfl⟩)
  intro hit
  exact ⟨check x,len x,hit,(locked_bit s P z x x dir).mpr rfl⟩

def rowOpen (strict : Bool) (u : Bits) :=
  reaches s dir u ∧ (strict=true →
    observe s dir true (pairFst u) (pairFst (pairSnd u)++pairSnd (pairSnd u))≠true)

theorem row_fp (strict : Bool) : FPPred (rowOpen s dir strict) := by
  have a := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have b := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have c := (poly s dir true).comp (mem_FP_pair pairFst_mem_FP (Cobham.appendFn_mem_FP a b))
  cases strict
  · exact (reaches_fp s dir).of_iff fun _ => by simp [rowOpen]
  refine ((reaches_fp s dir).and c.not).of_iff fun _ => ?_
  simp [rowOpen,Function.comp_apply]

theorem actual (P : Pairs p n) (z : Bits) {r : Record q A l B}
    {f : Slot E → Input n} (order : Sorted r f) (inj : Function.Injective f)
    (i a : Slot E) (strict : Bool) :
    rowOpen s dir strict (ask P z (f i) (f a)) ↔
      i∈opened r (r.clock a+1+strict.toNat) := by
  rw [rowOpen,reaches_iff,time_iff,order]
  have eq : observe s dir true (pairFst (ask P z (f i) (f a)))
      (pairFst (pairSnd (ask P z (f i) (f a)))++pairSnd (pairSnd (ask P z (f i) (f a))))=true ↔
      r.clock i=r.clock a := by
    simp only [ask,pairFst_pair,pairSnd_pair]
    exact (locked_bit s P z (f i) (f a) dir).trans (inj.eq_iff.trans r.injective.eq_iff.symm)
  rw [Ne,eq]
  cases strict <;> simp
  omega

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.reaches_fp
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.reaches_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.row_fp
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.actual
