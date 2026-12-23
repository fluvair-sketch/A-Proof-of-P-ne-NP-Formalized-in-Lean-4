import TandemParity

/-! Every row has three actual literal slots. There are thirteen
clauses per half block. Interchanging even and odd adds and removes
the same 78 bits for each original position. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

theorem row_size (z : Bits) (b d : Bool) (j : ℕ) : (row z b d j).length=3 := by
  cases d <;> rfl
theorem typed_half (z : Bits) (b d : Bool) : CNF.Is3CNF (half z b d) := by
  intro c h
  obtain ⟨j,_,k⟩ := List.mem_flatMap.mp h
  simp only [unit,check,parity,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at k
  rcases k with rfl|(((rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl))|(rfl|rfl|rfl|rfl))
  · exact row_size _ _ _ _
  all_goals rfl

theorem typed (z : Bits) (d : Bool) : (board z d).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with k|k
  · exact Overall.typed _ _ k
  rcases List.mem_append.mp k with l|l <;> exact typed_half _ _ _ _ l

theorem size_of_row (z : Bits) (d : Bool) (j : ℕ) :
    (row z true d j).encode.length=(row z false d j).encode.length+6 := by
  cases d <;> simp only [row,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar,localLit,copy,loc,Bool.false_eq_true,ite_false,
    ite_true,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem size_of_gate (z : Bits) (d : Bool) (j : ℕ) (k : Fin 3) :
    (check z true d j k).encode.length=(check z false d j k).encode.length+24 := by
  simp only [check,parity,CNF.encode_cons,List.length_append,Clause.length_encode,
    List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar,aux,useVar,loc,
    Bool.toNat_true,Bool.toNat_false]
  omega

theorem size_of_unit (z : Bits) (d : Bool) (j : ℕ) :
    (unit z true d j).encode.length=(unit z false d j).encode.length+78 := by
  simp only [unit,CNF.encode_cons,List.length_append,CNF.encode_append,size_of_gate,size_of_row]
  omega
theorem width (z : Bits) (d : Bool) :
    (CNF.encode (half z true d)).length=(CNF.encode (half z false d)).length+78*span z := by
  have len (l : List ℕ) :
      (CNF.encode (l.flatMap (unit z true d))).length=
      (CNF.encode (l.flatMap (unit z false d))).length+78*l.length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.flatMap_cons,CNF.encode_append,List.length_append,List.length_cons,
        size_of_unit,ih]
      omega
  simpa only [half,List.length_range] using len (List.range (span z))
theorem balanced (z : Bits) : (emit true z).length=(emit false z).length := by
  simp only [emit,board,CNF.encode_append,List.length_append,width]
  change _+((CNF.encode (half z false false)).length+((CNF.encode (half z false true)).length+78*span z))=
      _+((CNF.encode (half z false true)).length+((CNF.encode (half z false false)).length+78*span z))
  omega

end
end KnotRoundTrip.Next.Shore.Tandem
