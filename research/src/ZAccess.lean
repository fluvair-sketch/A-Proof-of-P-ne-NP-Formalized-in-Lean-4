import ZCount
import GHeight

/-! An explicit word printer may compute the length and any indexed
letter in uniform polynomial time. This is much more permissive than
requiring a specific change of a specific diagram. The number of letters
is polynomially bounded by the unary length computation. -/
namespace KnotRoundTrip.Next.Readout
open Complexity
open BarrierRoundTrip.Stars (W)
open scoped Classical
noncomputable section

structure Printer (w : W → Tape) : Prop where
  length : UnaryFn (fun z => (w z).length)
  test : ∀ i b, FPPred (fun z => (w (pairFst z))[(pairSnd z).length]?=some (i,b))

def tail (w : W → Tape) (u : W) := (w (pairFst u)).drop ((pairSnd u).length+1)
theorem suffix {w : W → Tape} (e : Printer w) : Printer (tail w) := by
  constructor
  · exact (e.length.lift.sub (UnaryFn.index.add (UnaryFn.const 1))).of_eq
      (fun _ => by rw [tail,List.length_drop])
  intro i b
  have k := (UnaryFn.index.lift.add (UnaryFn.const 1)).add UnaryFn.index
  have vals := mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) k.mem_FP
  exact ((e.test i b).comp vals).of_iff fun z => by
    simp [tail,List.getElem?_drop]

theorem tally (n : ℕ) (w : W → Tape) (e : Printer w) (i : ℕ) (b : Bool) :
    UnaryFn (fun z => ways n i b (w z)) := by
  induction n generalizing i b w with
  | zero => exact (UnaryFn.const (if b then 1 else 0)).of_eq fun z => by rw [ways]
  | succ n ih =>
    have y := UnaryFn.ite (e.test i true) (ih (tail w) (suffix e) (i+1) b) (UnaryFn.const 0)
    have r := UnaryFn.ite (e.test i false) (ih (tail w) (suffix e) (i+1) (!b)) (UnaryFn.const 0)
    apply (e.length.sum (y.add r)).of_eq
    intro z
    rw [ways]
    simp only [tail,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem sign {w : W → Tape} (e : Printer w) :
    FPPred (fun z => Brunnian.magnus 4 (w z)≤0) := by
  apply (FPPred.le (tally 4 w e 0 true) (tally 4 w e 0 false)).of_iff
  intro z;rw [top];omega

theorem constant (u : Tape) : Printer (fun _ => u) := by
  refine ⟨UnaryFn.const _,fun i b => ?_⟩
  have a := UnaryFn.index.min (UnaryFn.const u.length)
  have t := FPPred.of_bounded_key a.mem_FP (L:=u.length)
    (fun _ => by rw [List.length_replicate];exact min_le_right _ _)
    (fun x => u[x.length]?=some (i,b))
  refine t.of_iff (fun z => ?_)
  rw [List.length_replicate]
  by_cases h : (pairSnd z).length≤u.length
  · rw [min_eq_left h]
  rw [min_eq_right (by omega),List.getElem?_eq_none (le_refl _),
    List.getElem?_eq_none (by omega : u.length≤(pairSnd z).length)]

theorem choice {L : Language} (p : L∈P) (u v : Tape) :
    Printer (fun z => if z∈L then u else v) := by
  have test : FPPred (fun z => z∈L) := exists_decisionFn_of_mem_P p
  constructor
  · exact (UnaryFn.ite test (UnaryFn.const u.length) (UnaryFn.const v.length)).of_eq fun z =>
      by by_cases h : z∈L <;> simp [h]
  intro i b
  have a := test.lift
  apply ((a.and ((constant u).test i b)).or (a.not.and ((constant v).test i b))).of_iff
  intro z
  by_cases h : pairFst z∈L <;> simp [h]
end
end KnotRoundTrip.Next.Readout
