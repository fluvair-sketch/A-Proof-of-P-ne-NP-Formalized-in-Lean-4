import AnyBoard

/-! Fixed lists of copies, with the actual native binary clause layout. Each auxiliary wire is assigned one physical column; repeated clauses keep different auxiliary columns. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Fourth (letter)
open Tandem (Typesets Writes)
variable {A B : W → W} {U : W → ℕ}
theorem pos_fp (q : Key) (r : ℕ) (h : UnaryFn U) : UnaryFn (fun x => cell q (U x) r) :=
  (((UnaryFn.const 3).add ((UnaryFn.const 32).mul h)).add (UnaryFn.const (4*num q))).add
    (UnaryFn.const r)
theorem put (q : Key) (i : Fin 3) {R : W → Clause} (t : Typesets R) :
    Typesets (fun x => bit q (pairFst x) (pairSnd x).length i :: R x) := by
  have u := Tandem.data_fp i
  exact Elevator.Middle.write_lit (pos_fp q 0 u.index) u.sign t
theorem block_fp (q : Key) : Writes (fun x => block (pairFst x) q (pairSnd x).length) := by
  have wire (i) := pos_fp q i UnaryFn.index
  have first := Tandem.column (!q.1) (!q.2.1) true (UnaryFn.const 0) (UnaryFn.const 1) (wire 1)
  have more := Tandem.column false (!q.2.2) true (wire 1) (UnaryFn.const 2) (wire 2)
  have pen := TapeCuts.emit_lit false (wire 2) (put q 0 (TapeCuts.emit_lit true (wire 3) Tandem.nilC))
  have last := TapeCuts.emit_lit false (wire 3) (put q 1 (put q 2 Tandem.nilC))
  exact TapeCuts.emit_clause first (TapeCuts.emit_clause more
    (TapeCuts.emit_clause pen (TapeCuts.emit_clause last Tandem.nilF)))
theorem branch_fp (q : Key) : Writes (fun z => branch z q) :=
  TapeCuts.emit_array (UnaryFn.length Tandem.message_fp) (fun z => block z q) (block_fp q)
theorem branches_fp (l : List Key) : Writes (fun z => l.flatMap (branch z)) := by
  induction l with
  | nil => exact Tandem.nilF
  | cons i l ih => exact Tandem.append (branch_fp i) ih
theorem included_fp (keep : Key → Prop) : Writes (included keep) :=
  branches_fp (keys.filter (fun p => decide (keep p)))
theorem text_fp : text∈FP := included_fp (fun _ => True)

end
end KnotRoundTrip.Next.AnyTicket
