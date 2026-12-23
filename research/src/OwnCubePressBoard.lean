import OwnCubeRefundLedger
import ArityResult

/-! Return to the existing public P board, not to a summary of
the answer. The only public inputs of the reverse printer are
the board, the selected direction, and the position of the
condition. Both directions preserve the same original arity. -/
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

variable {φ ψ : CNF} {x u w : Bits}

def clause (lock : Bool) (k : ℕ) : Clause := [⟨!lock,k⟩,⟨false,k⟩,⟨false,k⟩]

def translate (lock : Bool) (k : ℕ) (φ : CNF) : CNF := clause lock k :: φ

def expand (d lock : Bool) (k : ℕ) (board : Bits) :=
  translate lock k (Scope.reverse d board)

theorem syntax3 (lock : Bool) (k : ℕ) (good : φ.Is3CNF) :
    (translate lock k φ).Is3CNF := by
  intro c m
  rcases List.mem_cons.mp m with rfl|old
  · rfl
  exact good c old

theorem condition (lock : Bool) (k : ℕ) (φ : CNF) (w : Bits) :
    CNF.eval w (translate lock k φ)=true ↔
      CNF.eval w φ=true ∧ (lock=true → Assignment.get w k=false) := by
  rw [translate,CNF.eval_cons,Bool.and_eq_true]
  cases lock <;> cases h : Assignment.get w k <;>
    simp [clause,Clause.eval,Lit.eval,h]

theorem commute (d lock : Bool) (k : ℕ) (good : φ.Is3CNF) :
    let middle := Scope.Arity.word φ.encode
    let depth := Scope.readWidth middle
    Scope.same (expand d lock k middle) (translate lock k φ) ∧
    Scope.Arity.reprint depth (expand d lock k middle)=
      Scope.Arity.reprint depth (translate lock k φ) := by
  let middle := Scope.Arity.word φ.encode
  have equal : Scope.same (Scope.reverse d middle) φ := by
    intro a
    have q := (Scope.reverses d middle a).trans (Scope.Arity.reconstructed φ.encode a)
    rw [Scope.decoded_input good] at q
    exact q
  have same : Scope.same (expand d lock k middle) (translate lock k φ) := by
    intro a
    change (Clause.evalTotal a (clause lock k) && CNF.evalTotal a (Scope.reverse d middle))=
      (Clause.evalTotal a (clause lock k) && CNF.evalTotal a φ)
    rw [equal a]
  exact ⟨same,Scope.Arity.equal _ (syntax3 _ _ (Scope.type_reverse d middle)) (syntax3 _ _ good) same⟩

theorem balanced (d : Bool) (k : ℕ) (board : Bits) :
    (expand d true k board).encode.length=(expand d false k board).encode.length := by
  simp only [expand,translate,CNF.encode_cons,List.length_append,clause,Clause.encode_cons,
    Lit.encodeRaw,List.length_cons,doubleBits_length]

theorem fixed_printer (d lock : Bool) (k : ℕ) :
    (fun m => (expand d lock k m).encode) ∈ FP :=
  TapeCuts.emit_clause (constFn_mem_FP _) (Scope.both_fp d)

theorem printer (d lock : Bool) :
    (fun u => (expand d lock (pairSnd u).length (pairFst u)).encode)∈FP := by
  have text : (fun u => (clause lock (pairSnd u).length).encode)∈FP := by
    have empty : (fun _ : Bits => Clause.encode [])∈FP := constFn_mem_FP _
    exact Elevator.Middle.write_lit UnaryFn.index (FPPred.const ((!lock)=true))
      (Elevator.Middle.write_lit UnaryFn.index (FPPred.const (false=true))
        (Elevator.Middle.write_lit UnaryFn.index (FPPred.const (false=true)) empty))
  exact TapeCuts.emit_clause text (mem_FP_comp pairFst_mem_FP (Scope.both_fp d))

theorem programs (s : Supply) :
    Scope.Arity.word∈FP ∧
    (∀ d lock, (fun u => (expand d lock (pairSnd u).length (pairFst u)).encode)∈FP) ∧
    ∀ x, (Scope.Arity.word x).length=12+48*(x.length+1)^3 ∧
      ∀ d, Scope.Arity.reprint (Scope.readWidth (Scope.Arity.word x))
        (Scope.reverse d (Scope.Arity.word x))=Scope.Arity.word x :=
  ⟨Scope.Arity.cost.mpr (Own.Source.supply ⟨s⟩),printer,fun x =>
    ⟨Scope.Arity.length x,Scope.Arity.closed x⟩⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.commute
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.balanced
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.printer
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.programs
