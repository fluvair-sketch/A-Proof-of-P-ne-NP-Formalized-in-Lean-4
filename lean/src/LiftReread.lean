import LiftGates
import Complexitylib.Classes.P.BoundedQuant

/-!
The context can be joined to the complete old word. A single P
test on the joined word answers the chosen question. Six fixed P
tests even recover the whole selected layout, uniformly in m.
-/
namespace Elevator.Context
open Complexity Complexity.SAT LivePairs LiveFork FixedTests
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section
variable {m : ℕ}
def tape (z : W) := unroll (pairSnd z)
def count (z : W) := (tape z).length/7
def hit (i : Fin 6) (z : W) :=
  ∃ n<count z, Assignment.get (tape z) (6*n+i.val)=true ∧
    Assignment.get (tape z) (6*count z+n)=true
def answer (z : W) :=
  ∃ i : Fin 6, hit i z ∧ Assignment.get (tape z) (7*count z+i.val)=true

theorem tape_fp : tape∈FP := mem_FP_comp pairSnd_mem_FP unroll_fp
theorem count_fp : UnaryFn count := (UnaryFn.length tape_fp).div (UnaryFn.const 7)
theorem test_fp (i : Fin 6) : FPPred (hit i) := by
  have a := mem_FP_comp pairFst_mem_FP tape_fp
  have r := ((UnaryFn.const 6).mul UnaryFn.index).add (UnaryFn.const i.val)
  have t := ((UnaryFn.const 6).mul (count_fp.comp pairFst_mem_FP)).add UnaryFn.index
  have check := (FPPred.getBit a r).and (FPPred.getBit a t)
  apply (FPPred.exists_lt count_fp check).of_iff
  intro z
  simp only [hit,Assignment.get,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem answer_fp : FPPred answer :=
  BarrierRoundTrip.Context.finite_any fun i =>
    (test_fp i).and (FPPred.getBit tape_fp (((UnaryFn.const 7).mul count_fp).add (UnaryFn.const i.val)))

theorem load (x : Layout m) (j : Fin m) (b : Spec) :
    tape (packed (finalQ x j b))=raw x j b ∧ count (packed (finalQ x j b))=m := by
  have e : tape (packed (finalQ x j b))=raw x j b := by
    rw [tape,packed,finalQ,pairSnd_pair,front,decode]
  exact ⟨e,by rw [count,e,(lengths x j b).2.2.1];omega⟩

theorem picked (x : Layout m) (j : Fin m) (b : Spec) (i : Fin 6) :
    hit i (packed (finalQ x j b)) ↔ serial (x j)=i := by
  obtain ⟨a,d,_⟩ := read_raw x j b
  obtain ⟨e,c⟩ := load x j b
  rw [hit,c,e]
  constructor
  · rintro ⟨n,hn,p,q⟩
    let t : Fin m := ⟨n,hn⟩
    have same : t=j := of_decide_eq_true ((d t).symm.trans q)
    rw [← same]
    exact of_decide_eq_true ((a t i).symm.trans p)
  · intro p
    exact ⟨j.val,j.isLt,(a j i).trans (decide_eq_true p),(d j).trans (decide_eq_true rfl)⟩

theorem correct (x : Layout m) (j : Fin m) (b : Spec) :
    answer (packed (finalQ x j b)) ↔ b (serial (x j))=true := by
  obtain ⟨_,_,q⟩ := read_raw x j b
  obtain ⟨e,c⟩ := load x j b
  simp only [answer,picked,e,c,q]
  exact ⟨fun ⟨i,h,t⟩ => h.symm ▸ t,fun h => ⟨_,rfl,h⟩⟩

theorem recover : ∃ k, ∀ m, ∀ x z : Layout m, ∀ j l : Fin m, ∀ b c : Spec,
    view k (finalQ x j b)=view k (finalQ z l c) → x j=z l := by
  have tc (i : Fin 6) : BarrierRoundTrip.Thread.Absorbed (fun y => decide (hit i y)) := by
    obtain ⟨k,p⟩ := (FixedTests.test_iff {z | hit i z}).mp (FPPred.mem_P (test_fp i))
    refine ⟨k,fun a b e => ?_⟩
    exact decide_eq_decide.mpr (show hit i a ↔ hit i b from
      decide_eq_decide.mp (p.constant_on_types e))
  obtain ⟨k,read⟩ := BarrierRoundTrip.Thread.collect (f:=fun z i => decide (hit i z)) tc
  refine ⟨k,fun n x z j l b c same => ?_⟩
  have r := read (packed (finalQ x j b)) (packed (finalQ z l c)) same
  have e := decide_eq_decide.mp (congrFun r (serial (z l)))
  exact serial.injective ((picked x j b _).mp (e.mpr ((picked z l c _).mpr rfl)))

theorem open_at : ∃ k, ∀ K≥k, ∀ m, ∀ X : World → Layout m, ∀ j : Fin m,
    (∀ w, X w j=w) → (∀ w, common K (line X j) w={w}) ∧ ¬woven K (line X j) := by
  obtain ⟨k,p⟩ := recover
  refine ⟨k,fun K le n X j e => ?_⟩
  have only (u v : World) (h : full K (line X j) u=full K (line X j) v) : u=v := by
    have eq : view K (finalQ (X u) j orientation)=view K (finalQ (X v) j orientation) :=
      congrArg Prod.fst (congrFun (congrArg Prod.snd h) orientation)
    exact (e u).symm.trans ((p _ _ _ _ _ _ _ (LivePairs.lower le eq)).trans (e v))
  constructor
  · intro w
    ext u
    exact ⟨fun h => only u w h,fun h => (show u=w from h).symm ▸ (show w∈common K (line X j) w from rfl)⟩
  · intro h
    obtain ⟨w,a,_,_⟩ := (four_iff (scene e) _).mp h
    have d := congrArg Prod.snd (only _ _ a)
    exact (by decide : ∀ b : Bool, b≠(!b)) w.2 d
end
end Elevator.Context
#print axioms Elevator.Context.answer_fp
#print axioms Elevator.Context.correct
#print axioms Elevator.Context.recover
#print axioms Elevator.Context.open_at
