import LeafRange

/-! All parsing, including testing for membership in the range
of the compression at widths at least six, uses the current
public input alone. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def stride (z : W) := N z-6
def stop (z : W) := place (stride z)
def part (z : W) := (col false z).take (stride z)
def sign (z : W) := Assignment.get (col false z) (stride z)
def flipWord (z : W) (d : Bool) := part z++ending (sign z ^^ d)
def gated (z : W) := if canonical z then flipWord z true else Twin.impossible

theorem row_fp : FPPred rowEnd := by
  have q (d : Bool) : FPPred (fun z => ¬observed z (N z-1) d) := by
    refine (FPPred.getBit (Elevator.Middle.col_fp d) (size_fp.sub (UnaryFn.const 1))).of_iff ?_
    intro z;simp [observed,Assignment.get]
  refine ((q false).or (q true)).of_iff fun z => ?_
  simp only [rowEnd,Bool.exists_bool]

theorem recognized : FPPred canonical := by
  have a := Board.eq_fp id_mem_FP
    (print_fp (Elevator.Middle.col_fp false) (Elevator.Middle.col_fp true))
  have b := FPPred.eq (UnaryFn.length (Elevator.Middle.col_fp true)) size_fp
  exact a.and (b.and (clean_fp.and ((FPPred.le (UnaryFn.const 6) size_fp).and row_fp)))

theorem steps : UnaryFn stride := size_fp.sub (UnaryFn.const 6)
theorem stop_fp : UnaryFn stop := (UnaryFn.const 10).add ((UnaryFn.const 2).mul steps)
theorem part_fp : part∈FP := take_mem_FP (Elevator.Middle.col_fp false) steps
theorem sign_fp : FPPred (fun z => sign z=true) := by
  refine (FPPred.getBit (Elevator.Middle.col_fp false) steps).of_iff ?_
  intro z;simp [sign,Assignment.get]
theorem alter (d : Bool) : (fun z => flipWord z d)∈FP := by
  have b := sign_fp.ite_mem_FP (constFn_mem_FP (ending (true ^^ d)))
    (constFn_mem_FP (ending (false ^^ d)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP part_fp b) (fun z => ?_)
  unfold flipWord
  cases e : sign z <;> simp
theorem gated_fp : gated∈FP := recognized.ite_mem_FP (alter true) (constFn_mem_FP _)
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
