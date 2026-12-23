import TripletBlock

/-! Each panel reads exactly three variables per clause. Moving
between the left and right physical copy costs 150 extra unary
bits per block, independently of the role of that panel. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

def arity (C : CNF) := CNF.Is3CNF C
theorem union {A B : CNF} (p : arity A) (q : arity B) : arity (A++B) :=
  fun c k => (List.mem_append.mp k).elim (p c) (q c)
theorem typed_row (z : Bits) (b d : Bool) (j : ℕ) : arity (row z b d j) := by
  have a (i k l) : arity (Tandem.parity i k l) := by
    intro c t
    simp only [Tandem.parity,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl <;> rfl
  have g (i k l) : arity (constrain d i k l) := by
    cases d
    · intro c t
      simp only [constrain,Bool.false_eq_true,ite_false,oddZero,List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with rfl|rfl|rfl|rfl <;> rfl
    exact a _ _ _
  have f (i : Fin 3) : arity (triple z b d j i) := union (a _ _ _) (g _ _ _)
  have e : arity (pad z b d j) := by
    intro c t
    simp only [pad,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl <;> rfl
  intro c h
  rcases List.mem_cons.mp h with rfl|q
  · cases d <;> rfl
  exact union e (union (union (f 0) (f 1)) (f 2)) _ q
theorem typed (z : Bits) (d : Bool) : (board z d).Is3CNF := by
  have h (b r : Bool) : arity (half z b r) := by
    intro c t
    obtain ⟨j,_,k⟩ := List.mem_flatMap.mp t
    exact typed_row _ _ _ _ _ k
  exact union (Overall.typed _) (union (h _ _) (h _ _))

theorem even_price (i j k : ℕ) :
    (Tandem.parity i j k).encode.length=8*(i+j+k)+56 := by
  simp only [Tandem.parity,CNF.encode_cons,List.length_append,Clause.length_encode,List.foldr_cons,
    List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar,CNF.encode_nil,List.length_nil,
    List.length_cons]
  omega
theorem local_price (d : Bool) (i j k : ℕ) :
    (constrain d i j k).encode.length=8*(i+j+k)+56 := by
  cases d
  · simp only [constrain,Bool.false_eq_true,ite_false,oddZero,CNF.encode_cons,List.length_append,
      Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar,
      CNF.encode_nil,List.length_nil,List.length_cons]
    omega
  exact even_price _ _ _
theorem increase (z : Bits) (j : ℕ) (i : Fin 3) (k : Fin 5) :
    field z true j i k=field z false j i k+1 := by simp [field,loc,index];omega
theorem triple_change (z : Bits) (d : Bool) (j : ℕ) (i : Fin 3) :
    (triple z true d j i).encode.length=(triple z false d j i).encode.length+
      (if d then 40 else 48) := by
  simp only [triple,connection,lock,CNF.encode_append,List.length_append,local_price,even_price,ref,
    increase]
  cases d <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem row_change (z : Bits) (d : Bool) (j : ℕ) :
    (row z true d j).encode.length=(row z false d j).encode.length+150 := by
  simp only [row,CNF.encode_cons,List.length_append,CNF.encode_append,triple_change]
  cases d <;> simp only [pad,head,taut,lit,CNF.encode_cons,List.length_append,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar,
    increase,ite_true,Bool.false_eq_true,ite_false] <;> omega
theorem width (z : Bits) (d : Bool) :
    (half z true d).encode.length=(half z false d).encode.length+150*Tandem.span z := by
  have k (l : List ℕ) : (CNF.encode (l.flatMap (row z true d))).length=
      (CNF.encode (l.flatMap (row z false d))).length+150*l.length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.flatMap_cons,CNF.encode_append,List.length_append,List.length_cons,
        row_change,ih]
      omega
  simpa only [half,List.length_range] using k (List.range (Tandem.span z))
theorem balanced (z : Bits) : (emit true z).length=(emit false z).length := by
  simp [emit,board,CNF.encode_append,width,Tandem.mode]
  omega

end
end KnotRoundTrip.Next.Shore.Triplet
