import OwnCubePressBinary

/-! Two independent strings of unit constraints in the actual
exact-three encoding. The final formula is satisfiable precisely
on the diagonal. The guard expansion and variable shift preserve
the two-block factorization, including the fresh-variable names. -/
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

namespace Shared.Binary
open Feasible.Pins (extra)
variable {E : ℕ}

def units (x : Input E) := extra (List.ofFn x)
def puzzle (x y : Input E) := units x++units y
def code (x y : Input E) := (puzzle x y).encode

theorem typed (x : Input E) : (units x).Is3CNF := Feasible.Pins.legal _
theorem size (x : Input E) : (units x).length=E := by simp [units,extra]
theorem len (x y : Input E) : (units x).encode.length=(units y).encode.length :=
  Feasible.Pins.size (by simp)

theorem legal (x y : Input E) : (puzzle x y).Is3CNF := by
  intro c mem
  exact (List.mem_append.mp mem).elim (typed x c) (typed y c)

theorem reads (x : Input E) (w : Bits) :
    CNF.eval w (units x)=true ↔ ∀ i, Assignment.get w (Fin.val i)=x i := by
  have obtainBit (i : Fin E) : Assignment.get (List.ofFn x) i.val=x i := by
    have small : i.val<(List.ofFn x).length := by simp
    simp only [Assignment.get,List.getElem?_eq_getElem small,List.getElem_ofFn,Option.getD_some]
  rw [←CNF.evalTotal_get_internal,units,Feasible.Pins.eval,List.length_ofFn]
  constructor
  · intro a i
    exact (a i.val i.isLt).trans (obtainBit i)
  intro a k hk
  exact (a ⟨k,hk⟩).trans (obtainBit ⟨k,hk⟩).symm

theorem truth (x y : Input E) : code x y∈SAT.language ↔ x=y := by
  rw [code,ThreeSAT.mem_language_iff_reduction_mem,Twin.direct rfl (legal x y),
    ThreeSAT.encode_mem_language_iff,and_iff_right (legal x y)]
  simp only [CNF.Satisfiable,puzzle,CNF.eval_append,Bool.and_eq_true,reads]
  constructor
  · rintro ⟨w,a,b⟩
    exact funext fun i => (a i).symm.trans (b i)
  rintro rfl
  have pass (i : Fin E) : Assignment.get (List.ofFn x) i.val=x i := by
    have small : i.val<(List.ofFn x).length := by simp
    simp only [Assignment.get,List.getElem?_eq_getElem small,List.getElem_ofFn,Option.getD_some]
  exact ⟨_,pass,pass⟩

def initial (k : ℕ) (φ : CNF) := (CNF.to3Aux k (φ.map Guard.prepend)).1

theorem start (k : ℕ) (a b c : Lit) (t : CNF) :
    initial k ([a,b,c]::t)=[Guard.pin,Fan.rise a,Lit.pos k]::
    [Lit.negVar k,Fan.rise b,Fan.rise c]::initial (k+1) t := by
  simp only [initial,List.map_cons,CNF.to3Aux,Guard.prepend,Clause.mapVar,
    List.map_nil,Clause.to3CNF,List.cons_append,List.nil_append,Fan.rise]
  rfl

theorem append (k : ℕ) {φ : CNF} (good : φ.Is3CNF) (ψ : CNF) :
    Fan.part k (φ++ψ)=initial k φ++Fan.part (k+φ.length) ψ := by
  induction φ generalizing k with
  | nil => rfl
  | cons c φ ih =>
    obtain ⟨width,ok⟩ := CNF.is3CNF_cons.mp good
    obtain ⟨a,b,c,rfl⟩ := Fan.triple width
    rw [List.cons_append,Fan.part_cons,start,ih _ ok,List.length_cons,
      show k+1+φ.length=k+(φ.length+1) by omega];rfl

def offset (E : ℕ) := Guard.counter (puzzle (E:=E) (fun _ => false) (fun _ => false))
theorem counter (x y : Input E) : Guard.counter (puzzle x y) = offset E := by
  let o : Input E := fun _ => false
  change _=Guard.counter (puzzle o o)
  rw [Guard.counter,Guard.counter,Fan.initial (legal x y),Fan.initial (legal o o)]
  simp only [puzzle,CNF.encode_append,List.length_append,len x o,len y o,size]

def left (x : Input E) := initial (offset E) (units x)
def right (y : Input E) := Fan.part (offset E+E) (units y)

theorem sections (x y : Input E) :
    send (code x y)=pinFirst.encode ++
      (CNF.mapVar (·+1) (left x)).encode ++ (CNF.mapVar (·+1) (right y)).encode := by
  rw [send,code,Fan.formula_word (legal x y),counter,puzzle,append _ (typed x),size,
    CodeWindows.shift_formula]
  unfold left right
  rw [CNF.mapVar,List.map_append,CNF.encode_append,List.append_assoc]
  rfl

end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.truth
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.append
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.sections
