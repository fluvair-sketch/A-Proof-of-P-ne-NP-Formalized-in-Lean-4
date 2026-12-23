import LatchCNF

/-! Uniform expansion. The additional clauses depend on positions
and sizes only. Different directed edges retain their independent
input tests. No computation of equality is part of printing. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

open Flags (item indexed triple)
open Fence (source extent_fp)
variable {Z : W → W} {J K : W → ℕ} {C D : W → CNF}

theorem plus (p : (fun z => (C z).encode)∈FP) (q : (fun z => (D z).encode)∈FP) :
    (fun z => (C z++D z).encode)∈FP :=
  mem_FP_of_eq (Cobham.appendFn_mem_FP p q) (fun _ => (CNF.encode_append _ _).symm)
theorem one {f : W → Lit} (u : item f) : (fun z => CNF.encode [require (f z)])∈FP :=
  triple (item.minus (UnaryFn.const 0)) u u

theorem restrict_fp (p : Z∈FP) (j : UnaryFn J) (k : UnaryFn K) :
    (fun z => CNF.encode [restrict (Z z) (J z) (K z)])∈FP := by
  have t := item.minus (UnaryFn.const 0)
  have u := item.minus ((Flags.start_fp.comp p).add (j.add (UnaryFn.const 1)))
  have v := (Flags.start_fp.comp p).add (k.add (UnaryFn.const 1))
  have h := (FPPred.eq j k).ite_mem_FP (triple t u (item.plus v)) (triple t u (item.minus v))
  refine mem_FP_of_eq h fun z => ?_
  rw [restrict];split <;> rfl

theorem pairs_fp : (fun z => (pairs (source z) z).encode)∈FP := by
  have b := extent_fp.sub (UnaryFn.const 1)
  apply TapeCuts.emit_array b
    (fun z i => (List.range ((source z).size-1)).map (restrict z i))
  apply indexed (b.comp pairFst_mem_FP)
    (fun a j => restrict (pairFst a) (pairSnd a).length j)
  exact restrict_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (UnaryFn.index.comp pairFst_mem_FP) UnaryFn.index

theorem blank_fp : (fun z => (blank z).encode)∈FP :=
  indexed (Flags.start_fp.sub (UnaryFn.const 3)) (fun _ j => require (Lit.negVar (j+3)))
    (one (item.minus (UnaryFn.index.add (UnaryFn.const 3))))
theorem check_fp : (fun z => (check (source z) z).encode)∈FP :=
  plus (one (item.plus (UnaryFn.const 2))) (plus (one (item.minus Flags.start_fp))
    (plus (one (item.plus (Fence.wire_fp id_mem_FP (UnaryFn.const 1))))
     (plus (one (item.plus Fence.post_fp)) (one (item.minus Fence.end_fp)))))

theorem body_fp (d : Bool) : (fun z => (body (source z) d z).encode)∈FP := by
  refine mem_FP_of_eq (drop_mem_FP (Fence.grown_fp d) (UnaryFn.const 60)) fun z => ?_
  rw [Seam.text,old,CNF.encode_append,←Spot.Ordered.head_size true,List.drop_left]

theorem prints (d : Bool) : (fun z => text (source z) d z)∈FP :=
  plus (plus (C:=fun _ => front) (constFn_mem_FP _) (body_fp d))
    (plus check_fp (plus blank_fp pairs_fp))

def print (d : Bool) (z : W) :=
  if Flags.marked z then formula (source z) d z else Elevator.Middle.expand z
def emit (d : Bool) (z : W) := (print d z).encode

theorem compiler (d : Bool) : emit d∈FP := by
  refine mem_FP_of_eq (Flags.test_fp.ite_mem_FP (prints d) Elevator.Middle.right_fast)
    fun z => ?_
  rw [emit,print];split <;> rfl
theorem exact_three (d : Bool) (z : W) : (print d z).Is3CNF := by
  rw [print];split
  · exact typed _ _ _
  exact Elevator.Middle.valid _
theorem equal_length (d : Bool) (z : W) : (emit d z).length=(emit false z).length := by
  rw [emit,emit,print,print];split
  · exact length _ _ _
  rfl
theorem identified (d : Bool) (w : W) :
    print d (board w)=formula (source (board w)) d (board w) :=
  ite_eq_left (Flags.entry _)
theorem entry (d : Bool) (w : W) :
    emit d (board w)=text (source (board w)) d (board w) := by rw [emit,identified];rfl
end
end KnotRoundTrip.Next.Latch
