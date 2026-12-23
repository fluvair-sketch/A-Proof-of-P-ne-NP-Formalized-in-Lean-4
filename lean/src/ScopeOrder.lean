import ScopeSyntax

/-! Both directions of the print order can be fixed in advance. The two programs read only the current P problem. Reverse order changes neither the length nor the solution relation. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open BarrierRoundTrip
theorem mirror (z : W) (l : List ℕ) :
    (l.flatMap (piece z)).reverse=l.reverse.flatMap (piece z) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have t : (piece z k).reverse=piece z k := by unfold piece;split <;> simp
    simp only [List.flatMap_cons,List.reverse_append,ih,t,List.reverse_cons,
      List.flatMap_append,List.flatMap_nil,List.append_nil]
theorem reverse_table (z : W) : (table z).reverse =
    (List.range (slots (readWidth z))).flatMap (fun i =>
      piece z (slots (readWidth z)-1-i)) := by
  rw [table,mirror,List.range_eq_range',List.reverse_range',Nat.zero_add,List.flatMap_map,List.range_eq_range']
theorem reverse_fp : (fun z => CNF.encode (table z).reverse)∈FP := by
  have s := slots_fp read_fp
  have t := ((s.comp pairFst_mem_FP).sub (UnaryFn.const 1)).sub UnaryFn.index
  refine mem_FP_of_eq (TapeCuts.emit_array s
    (fun z i => piece z (slots (readWidth z)-1-i)) (unit_fp pairFst_mem_FP t)) ?_
  intro z;rw [reverse_table]
theorem both_fp (d : Bool) : (fun z => (reverse d z).encode)∈FP := by
  cases d
  · exact print_fp
  refine mem_FP_of_eq (asks_fp.ite_mem_FP reverse_fp (constFn_mem_FP
    (CNF.encode impossible.reverse))) ?_
  intro z
  simp only [reverse,ite_true,back]
  split <;> rfl
theorem count_eq (l : CNF) : (CNF.encode l.reverse).length=l.encode.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.reverse_cons,CNF.encode_append,CNF.encode_cons,List.length_append,
      CNF.encode_nil,List.length_nil,ih];omega
theorem equal_width (z : W) : (reverse true z).encode.length=(reverse false z).encode.length :=
  count_eq (back z)

end
end KnotRoundTrip.Next.Scope
