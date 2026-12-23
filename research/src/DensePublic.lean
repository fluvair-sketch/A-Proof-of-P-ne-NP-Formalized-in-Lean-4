import DenseDetector

/-! The Dense.time-space lower bound is simultaneously true of
one explicit P language. Both machines see the entire printed middle
board. Nothing about the control beyond this test family is used. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {k a j r m : W → ℕ} {x : W → W}
theorem small_fp (n : UnaryFn a) (p : UnaryFn k) :
    UnaryFn (fun z => small (a z) (k z)) :=
  (UnaryFn.const 2).powMin p (n.add (UnaryFn.const 1))
theorem bytes_fp (p : UnaryFn k) : UnaryFn (fun z => bytes (k z)) :=
  (((UnaryFn.const 13).mul (p.pow_const 2)).add ((UnaryFn.const 9).mul p)).add (UnaryFn.const 2)
theorem frame_fp (n : UnaryFn a) (p : UnaryFn k) :
    FPPred (fun z => frame (a z) (k z)) := by
  have h := small_fp n p
  have left := ((UnaryFn.const 2).mul h).mul (bytes_fp p)
  have center := ((UnaryFn.const 10).mul h).mul (p.pow_const 2)
  have v := (UnaryFn.const 192).mul (p.pow_const 3)
  have t := (UnaryFn.const 128).mul (p.pow_const 2)
  exact FPPred.eq (((left.add center).add v).add t) n
theorem place_fp (p : UnaryFn k) (q : UnaryFn r) (f : UnaryFn j) :
    UnaryFn (fun z => place (k z) (r z) (j z)) := by
  have u := (((UnaryFn.const 4).mul p).add ((UnaryFn.const 16).mul (UnaryFn.const 0))).add
    (UnaryFn.const 6)
  have v := (u.mul f).add ((UnaryFn.const 8).mul (f.pow_const 2))
  have w := (UnaryFn.const 2).mul
    ((p.add ((UnaryFn.const 4).mul ((UnaryFn.const 0).add f))).add (UnaryFn.const 1))
  exact (q.mul (bytes_fp p)).add (((p.pow_const 2).add ((UnaryFn.const 3).mul p)).add (v.add w))
theorem test_fp (t : x∈FP) (p : UnaryFn k) (d : UnaryFn m) (q : UnaryFn r) (f : UnaryFn j) :
    FPPred (fun z => matchAt (x z) (k z) (m z) (r z) (j z)) := by
  have pos := place_fp p q f
  have other := ((UnaryFn.length t).sub (d.mul (bytes_fp p))).add pos
  exact (Board.eq_fp (getBit_mem_FP t pos) (getBit_mem_FP t other)).of_iff
    fun _ => by simp only [matchAt,Assignment.get,List.cons.injEq,and_true]

theorem compare_fp : FPPred compare := by
  refine Inside.limited ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)) ?_
  apply (frame_fp (UnaryFn.length pairFst_mem_FP) UnaryFn.index).and
  have u := small_fp (UnaryFn.length pairFst_mem_FP) UnaryFn.index
  refine Inside.limited u ?_
  refine Inside.limited UnaryFn.index.lift ?_
  have p := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have e := test_fp p UnaryFn.index.lift.lift u.lift.lift UnaryFn.index.lift UnaryFn.index
  exact e

theorem public_test : language∈P :=
  FPPred.mem_P (compare_fp.comp (Elevator.Middle.col_fp false))

def control (k : ℕ) : Printed language (Table k) (boardSize k) (2*(center k).encode.length) where
  input := input
  left := left
  gap := wall k
  right := right
  first := 10+2*side k
  same := (panel false k).same
  space := (panel false k).space
  concat := pieces
  length := length
  truth := fun u v => (same false u v).trans (meaning false u v).2.2.1

theorem same_bound {n : ℕ} {M : TM n} {T S : ℕ → ℕ}
    (h : M.DecidesInTimeSpace language T S) (k : ℕ) :
    bits k*(2*(10*gapCount k+192*k^3+128*k^2)) ≤
      Multiple.exponent M (S (boardSize k))*T (boardSize k) := by
  rw [←space]
  exact (control k).physical (many k) h

end
end KnotRoundTrip.Next.Dense
