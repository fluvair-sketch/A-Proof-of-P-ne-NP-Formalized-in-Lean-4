import FourthRaise

/-! A global FP printer for the actual binary 3-CNF. The local block compiler uses the existing standard reduction and its fixed four auxiliary addresses. No four-position decision occurs in the printer. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Tandem (Typesets Writes)
theorem wire_fp (r : ℕ) : UnaryFn (fun x => wire (pairSnd x).length r) :=
  ((UnaryFn.const 6).add ((UnaryFn.const 5).mul UnaryFn.index)).add (UnaryFn.const (r+1))
theorem put (i : Fin 3) {R : W → Clause} (t : Typesets R) :
    Typesets (fun x => lit (pairFst x) (pairSnd x).length i :: R x) := by
  have u := Tandem.data_fp i
  exact Elevator.Middle.write_lit ((UnaryFn.const 6).add ((UnaryFn.const 5).mul u.index)) u.sign t
theorem part_fp : Writes (fun x => block (pairFst x) (pairSnd x).length) := by
  have last := TapeCuts.emit_lit false (wire_fp 3) (put 1 (put 2 Tandem.nilC))
  have pen := TapeCuts.emit_lit false (wire_fp 2) (put 0
    (TapeCuts.emit_lit true (wire_fp 3) Tandem.nilC))
  exact TapeCuts.emit_clause (Tandem.column false false true (UnaryFn.const 0)
    (UnaryFn.const 1) (wire_fp 0))
    (TapeCuts.emit_clause (Tandem.column false false true (wire_fp 0) (UnaryFn.const 2) (wire_fp 1))
    (TapeCuts.emit_clause (Tandem.column false false true (wire_fp 1) (UnaryFn.const 3) (wire_fp 2))
    (TapeCuts.emit_clause pen (TapeCuts.emit_clause last Tandem.nilF))))
theorem text_fp : text∈FP := by
  have u : Writes (fun _ => head) := constFn_mem_FP _
  have k := TapeCuts.emit_array (UnaryFn.length Tandem.message_fp) block part_fp
  exact Tandem.append u k
def input (x : W) := text (Tandem.middle x)
theorem input_fp : input∈FP := mem_FP_comp Tandem.start_fp text_fp
theorem truth (x : W) : Tandem.test (Tandem.middle x) ↔ x∈SAT.language := Tandem.original x
theorem positive (x : W) : input x∈ThreeSAT.language := live _

end
end KnotRoundTrip.Next.Fourth
