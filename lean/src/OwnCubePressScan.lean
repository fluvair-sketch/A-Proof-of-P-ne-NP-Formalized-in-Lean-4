import OwnCubePressMany

/-! A higher-level control must not receive the two source strings
as extra inputs. Read the second literal of every clause from the
same final question. This is an FP predicate on all raw words,
including malformed encodings. -/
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

namespace Shared.Scan
open Shore.Pick (nextBlock stream)
open PNPBlueprint.FixedAlternation.NativeSafety (nativeStepWordEq_FP)

def mark (φ : CNF) (a : Lit) := ∃ b c : Lit, [b,a,c]∈φ
def blank : Lit := ⟨false,0⟩
def cell (x : Bits) (i : ℕ) := (stream x i).second
def clear (x : Bits) :=
  ∀ i<x.length, ∀ j<x.length, (cell x i).var=(cell x j).var → (cell x i).sign=(cell x j).sign

theorem read_cell {f : Bits → Bits} {n : Bits → ℕ} (fp : f∈FP) (len : UnaryFn n) :
    UnaryFn (fun z => (cell (f z) (n z)).var) ∧
      FPPred (fun z => (cell (f z) (n z)).sign=true) := by
  have fast : Shore.Pick.step∈FP := drop_mem_FP
    (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) (UnaryFn.const 2)
  have read := iterate_mem_FP_of_step_le fast fp len.mem_FP 0
    (fun x j _ => by rw [Function.iterate_succ_apply'];exact Shore.Pick.size_step _)
  have exact : (fun z => (Shore.Pick.step^[n z] (f z)))∈FP := by
    apply mem_FP_of_eq read
    intro z
    simp
  have item := mem_FP_comp (mem_FP_comp exact pairSnd_mem_FP) pairFst_mem_FP
  exact ⟨(UnaryFn.length item).sub (UnaryFn.const 1),FPPred.getBit item (UnaryFn.const 0)⟩

theorem clear_fp : FPPred clear := by
  let valid (x : Bits) (i : ℕ) := ∀ j<x.length,
    (cell x i).var=(cell x j).var → (cell x i).sign=(cell x j).sign
  have row : FPPred (fun z => valid (pairFst z) (pairSnd z).length) := by
    have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
    have i := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
    obtain ⟨a,b⟩ := read_cell x (UnaryFn.length i)
    obtain ⟨c,d⟩ := read_cell x UnaryFn.index
    have test := (FPPred.eq a c).not.or ((b.and d).or (b.not.and d.not))
    refine (FPPred.forall_lt (UnaryFn.length pairFst_mem_FP) test).of_iff fun z => ?_
    simp only [valid,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    cases (cell (pairFst z) (pairSnd z).length).sign <;>
      cases (cell (pairFst z) j).sign <;> simp
  refine (FPPred.forall_lt (UnaryFn.length id_mem_FP) row).of_iff fun z => ?_
  simp only [clear,valid,id_eq,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem mark_cons (a b c m : Lit) (φ : CNF) :
    mark ([a,b,c]::φ) m ↔ m=b ∨ mark φ m := by
  simp only [mark,List.mem_cons,List.cons.injEq,and_true]
  constructor
  · rintro ⟨p,q,⟨_,eq,_⟩|old⟩
    · exact .inl eq
    exact .inr ⟨p,q,old⟩
  rintro (rfl|⟨p,q,old⟩)
  · exact ⟨a,c,.inl ⟨rfl,rfl,rfl⟩⟩
  exact ⟨p,q,.inr old⟩

theorem read_all {φ : CNF} (legal : φ.Is3CNF) :
    (∀ i, mark φ (cell φ.encode i) ∨ cell φ.encode i=blank) ∧
    ∀ m, mark φ m → ∃ i<φ.encode.length, cell φ.encode i=m := by
  induction φ with
  | nil =>
    have eq (i) : Shore.Pick.step^[i] []=[] := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih];rfl
    refine ⟨fun i => .inr ?_,fun _ h => by simp [mark] at h⟩
    change (nextBlock (Shore.Pick.step^[i] [])).second=blank
    rw [eq];rfl
  | cons c tail ih =>
    obtain ⟨width,rest⟩ := CNF.is3CNF_cons.mp legal
    obtain ⟨a,b,c,rfl⟩ := Fan.triple width
    let text := CNF.encode ([a,b,c]::tail)
    obtain ⟨first,next⟩ := Shore.Pick.loaded a b c tail
    have here : cell text 0=b := by
      simp only [Shore.Pick.Block.clause,List.cons.injEq] at first
      exact first.2.1
    have after (i : ℕ) : cell text (i+1)=cell (CNF.encode tail) i := by
      rw [cell,stream,Function.iterate_succ_apply,show Shore.Pick.step text=(CNF.encode tail) from next];rfl
    have more : (CNF.encode tail).length<text.length := by
      unfold text; rw [CNF.encode_cons,List.length_append,List.length_append]
      simp
    obtain ⟨read,found⟩ := ih rest
    constructor
    · rintro (_|i)
      · exact .inl ((mark_cons ..).mpr (.inl here))
      rw [mark_cons,show cell _ (i+1)=_ from after i]
      exact (read i).imp_left Or.inr
    intro m yes
    rcases (mark_cons ..).mp yes with rfl|old
    · exact ⟨0,lt_of_le_of_lt (Nat.zero_le _) more,here⟩
    obtain ⟨i,small,ok⟩ := found m old
    exact ⟨i+1,lt_of_le_of_lt (Nat.succ_le_of_lt small) more,(after i).trans ok⟩

end Shared.Scan

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.clear_fp
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Scan.read_all
