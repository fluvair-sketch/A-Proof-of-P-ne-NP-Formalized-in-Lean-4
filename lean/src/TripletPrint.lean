import TripletBlock

/-! Middle-only uniform printing, including the four repeated
clauses and the dynamic signed copies. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

open Tandem (Writes Typesets column append nilF nilC data_fp message_fp)
open BarrierRoundTrip
variable {V W U : Bits → ℕ}
theorem coord_fp (b : Bool) (i : Fin 3) (r : Fin 5) :
    UnaryFn (fun x => field (pairFst x) b (pairSnd x).length i r) := by
  have base := ((UnaryFn.const 31).mul UnaryFn.index).add (UnaryFn.const 1)
  exact Overall.size_fp.lift.add (((base.add (UnaryFn.const (10*i.val))).add
    (UnaryFn.const (2*r.val))).add (UnaryFn.const b.toNat))
theorem addr_fp (e : UnaryFn V) : UnaryFn (fun x => addr (pairFst x) (V x)) :=
  Overall.size_fp.lift.add ((UnaryFn.const 31).mul e)
theorem ref_fp (b d : Bool) (i : Fin 3) :
    UnaryFn (fun x => ref (pairFst x) b d (pairSnd x).length i) := by
  cases d
  · exact coord_fp b i 0
  exact addr_fp (data_fp i).index

theorem alternative (d : Bool) (i : UnaryFn U) (j : UnaryFn V) (k : UnaryFn W) :
    Writes (fun x => constrain d (U x) (V x) (W x)) := by
  cases d
  · exact TapeCuts.emit_clause (column true false false i j k)
      (TapeCuts.emit_clause (column false true false i j k)
        (TapeCuts.emit_clause (column false false true i j k)
          (TapeCuts.emit_clause (column true false false i j k) nilF)))
  exact Tandem.parity_fp i j k

theorem triple_fp (b d : Bool) (i : Fin 3) :
    Writes (fun x => triple (pairFst x) b d (pairSnd x).length i) :=
  append (Tandem.parity_fp (coord_fp b i 1) (coord_fp b i 2) (ref_fp b d i))
    (alternative d (coord_fp b i 1) (coord_fp b i 3) (coord_fp b i 4))

theorem put (b : Bool) (i : Fin 3) {R : Bits → Clause} (p : Typesets R) :
    Typesets (fun x => lit (pairFst x) b (pairSnd x).length i :: R x) :=
  Elevator.Middle.write_lit (coord_fp b i 0) (data_fp i).sign p
theorem head_fp (b d : Bool) : Typesets (fun x => head (pairFst x) b d (pairSnd x).length) := by
  cases d
  · have f := coord_fp b 0 0
    exact column true false true f f f
  exact put b 0 (put b 1 (put b 2 nilC))

theorem pad_fp (b d : Bool) :
    Writes (fun x => pad (pairFst x) b d (pairSnd x).length) := by
  have t : UnaryFn (fun x => if d then field (pairFst x) b (pairSnd x).length 0 0
      else addr (pairFst x) (pairSnd x).length) := by
    cases d
    · exact addr_fp UnaryFn.index
    exact coord_fp b 0 0
  have c := column true false true t t t
  exact TapeCuts.emit_clause c (TapeCuts.emit_clause c (TapeCuts.emit_clause c (TapeCuts.emit_clause c nilF)))

theorem row_fp (b d : Bool) :
    Writes (fun x => row (pairFst x) b d (pairSnd x).length) :=
  TapeCuts.emit_clause (head_fp b d) (append (pad_fp b d) (append
    (append (triple_fp b d 0) (triple_fp b d 1)) (triple_fp b d 2)))
theorem half_fp (b d : Bool) : Writes (fun z => half z b d) :=
  TapeCuts.emit_array (UnaryFn.length message_fp) (fun z => row z b d) (row_fp b d)
theorem fast (d : Bool) : emit d∈FP :=
  append (P:=Overall.base) Overall.base_fp (append (half_fp false (Tandem.mode d false))
    (half_fp true (Tandem.mode d true)))

end
end KnotRoundTrip.Next.Shore.Triplet
