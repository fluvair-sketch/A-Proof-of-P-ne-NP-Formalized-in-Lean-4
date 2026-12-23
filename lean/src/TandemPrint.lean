import TandemScan

/-! Uniform printing of the exact two expansion programs. The
only argument at the entrance is the public middle word. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

open BarrierRoundTrip
variable {P Q : Bits → CNF} {U V W : Bits → ℕ}
def Writes (P : Bits → CNF) := (fun x => (P x).encode)∈FP
def Typesets (P : Bits → Clause) := (fun x => (P x).encode)∈FP

theorem nilC : Typesets (fun _ => []) := constFn_mem_FP _
theorem nilF : Writes (fun _ => []) := constFn_mem_FP _
theorem append (p : Writes P) (q : Writes Q) : Writes (fun x => P x++Q x) :=
  mem_FP_of_eq (Cobham.appendFn_mem_FP p q) (fun _ => (CNF.encode_append _ _).symm)

theorem column (a b c : Bool) (i : UnaryFn U) (j : UnaryFn V) (k : UnaryFn W) :
    Typesets (fun x => [⟨a,U x⟩,⟨b,V x⟩,⟨c,W x⟩]) :=
  TapeCuts.emit_lit a i (TapeCuts.emit_lit b j (TapeCuts.emit_lit c k nilC))
theorem parity_fp (i : UnaryFn U) (j : UnaryFn V) (k : UnaryFn W) :
    Writes (fun x => parity (U x) (V x) (W x)) :=
  TapeCuts.emit_clause (column true true false i j k)
    (TapeCuts.emit_clause (column true false true i j k)
      (TapeCuts.emit_clause (column false true true i j k)
        (TapeCuts.emit_clause (column false false false i j k) nilF)))

theorem put (b : Bool) (i : Fin 3) {R : Bits → Clause} (p : Typesets R) :
    Typesets (fun x => localLit (pairFst x) b (pairSnd x).length i :: R x) :=
  Elevator.Middle.write_lit (copy_fp b i) (data_fp i).sign p
theorem row_fp (b d : Bool) :
    Typesets (fun x => row (pairFst x) b d (pairSnd x).length) := by
  cases d
  · exact column true false true (copy_fp b 0) (copy_fp b 0) (copy_fp b 0)
  exact put b 0 (put b 1 (put b 2 nilC))

theorem unit_fp (b d : Bool) : Writes (fun x => unit (pairFst x) b d (pairSnd x).length) := by
  have t (i) : Writes (fun x => check (pairFst x) b d (pairSnd x).length i) :=
    parity_fp (aux_fp b i false) (aux_fp b i true) (use_fp b d i)
  exact TapeCuts.emit_clause (row_fp b d) (append (append (t 0) (t 1)) (t 2))

theorem half_fp (b d : Bool) : Writes (fun z => half z b d) :=
  TapeCuts.emit_array (UnaryFn.length message_fp) (fun z => unit z b d) (unit_fp b d)
theorem fast (d : Bool) : emit d∈FP :=
  append (P:=Overall.base) Overall.base_fp (append (half_fp false (mode d false))
    (half_fp true (mode d true)))

end
end KnotRoundTrip.Next.Shore.Tandem
