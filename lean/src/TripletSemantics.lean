import TripletBlock

/-! A complete assignment satisfies the printed board iff the
entire old visible prefix and both specified panels are legal. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

open Tandem (cat parity_correct)
def relation (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) (u : TotalAssignment) :=
  (u (field z b j i 1) ^^ u (field z b j i 2))=u (ref z b d j i) ∧
    couple d (u (field z b j i 1)) (u (field z b j i 3)) (u (field z b j i 4))

theorem row_ok (z : Bits) (b d : Bool) (j : ℕ) (u : TotalAssignment) :
    CNF.evalTotal u (row z b d j)=true ↔
      (d=true → ∃ i : Fin 3, u (field z b j i 0)=(code (formula z) (j,i)).sign) ∧
      ∀ i : Fin 3, relation z b d j i u := by
  have h (c : Clause) (g : CNF) : CNF.evalTotal u (c::g)=true ↔
      Clause.evalTotal u c=true ∧ CNF.evalTotal u g=true := iff_of_eq (Bool.and_eq_true _ _)
  have p : CNF.evalTotal u (pad z b d j)=true := by
    simp [pad,CNF.evalTotal,taut_ok]
  rw [row,h,head_ok,cat,and_iff_right p,cat,cat]
  simp only [triple,cat,connection,lock,parity_correct,constrained]
  apply and_congr_right
  intro _
  exact ⟨fun q i => by fin_cases i;exact q.1.1;exact q.1.2;exact q.2,
    fun q => ⟨⟨q 0,q 1⟩,q 2⟩⟩

theorem name (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) :
    ref z b d j i=loc z (attach b (.inl (.inl (reference d (formula z) (j,i)))) ) := by
  cases d <;> rfl

theorem half_ok (z : Bits) (b d : Bool) (u : TotalAssignment) :
    CNF.evalTotal u (half z b d)=true ↔
      installed d (formula z) (Tandem.span z) (read z u ∘ attach b) := by
  have h : CNF.evalTotal u (half z b d)=true ↔
      ∀ j<Tandem.span z, CNF.evalTotal u (row z b d j)=true := by
    simp only [CNF.evalTotal,List.all_eq_true,half,List.mem_flatMap,List.mem_range]
    exact ⟨fun p j l c v => p c ⟨j,l,v⟩,fun p c ⟨j,l,v⟩ => p j l c v⟩
  rw [h]
  simp_rw [row_ok,relation,name]
  exact ⟨fun p => ⟨⟨fun j l => (p j l).1,fun j l i => ((p j l).2 i).1⟩,
    fun j l i => ((p j l).2 i).2⟩,fun p j l =>
      ⟨p.1.1 j l,fun i => ⟨p.1.2 j l i,p.2 j l i⟩⟩⟩
def accepts (d : Bool) (z : Bits) (u : TotalAssignment) :=
  Overall.legal z u ∧ branch d (formula z) (Tandem.span z) (read z u)
theorem truth (z : Bits) (d : Bool) (u : TotalAssignment) :
    CNF.evalTotal u (board z d)=true ↔ accepts d z u := by
  rw [board,cat,Overall.rows,cat,half_ok,half_ok]
  exact and_congr_right fun _ => ⟨fun h b => by cases b;exact h.1;exact h.2,
    fun h => ⟨h false,h true⟩⟩
theorem together (z : Bits) (u : TotalAssignment) :
    CNF.evalTotal u (board z true ++ board z false)=true ↔
      Overall.legal z u ∧ joined (formula z) (Tandem.span z) (read z u) := by
  rw [cat,truth,truth]
  exact ⟨fun p => ⟨p.1.1,p.1.2,p.2.2⟩,fun p => ⟨⟨p.1,p.2.1⟩,p.1,p.2.2⟩⟩

end
end KnotRoundTrip.Next.Shore.Triplet
