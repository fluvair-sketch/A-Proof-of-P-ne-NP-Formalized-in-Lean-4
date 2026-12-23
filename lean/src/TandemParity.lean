import TandemSurvey

/-! The equations use four ordinary 3-clauses, with no auxiliary
coordinates. The other panel gets a tautology of arity three. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

def parity (i j k : ℕ) : CNF :=
  [[.pos i,.pos j,.negVar k],[.pos i,.negVar j,.pos k],
    [.negVar i,.pos j,.pos k],[.negVar i,.negVar j,.negVar k]]
def aux (z : Bits) (b : Bool) (j : ℕ) (i : Fin 3) (r : Bool) :=
  loc z b (.inr ((j,i),r))
def useVar (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) :=
  loc z b (.inl (reference d (formula z) (j,i)))
def copy (z : Bits) (b : Bool) (j : ℕ) (i : Fin 3) := loc z b (.inl (.inr (j,i)))
def check (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) :=
  parity (aux z b j i false) (aux z b j i true) (useVar z b d j i)
def localLit (z : Bits) (b : Bool) (j : ℕ) (i : Fin 3) : Lit :=
  ⟨(code (formula z) (j,i)).sign,copy z b j i⟩
def row (z : Bits) (b d : Bool) (j : ℕ) : Clause :=
  if d then [localLit z b j 0,localLit z b j 1,localLit z b j 2]
  else [Lit.pos (copy z b j 0),Lit.negVar (copy z b j 0),Lit.pos (copy z b j 0)]
def unit (z : Bits) (b d : Bool) (j : ℕ) : CNF :=
  row z b d j :: (check z b d j 0 ++ check z b d j 1 ++ check z b d j 2)
def half (z : Bits) (b d : Bool) := (List.range (span z)).flatMap (unit z b d)
def board (z : Bits) (d : Bool) :=
  Overall.base z ++ (half z false (mode d false) ++ half z true (mode d true))
def emit (d : Bool) (z : Bits) := (board z d).encode

theorem parity_correct (u : TotalAssignment) :
    CNF.evalTotal u (parity i j k)=true ↔ (u i ^^ u j)=u k := by
  simp only [parity,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,
    List.any_cons,List.any_nil,List.all_cons,List.all_nil]
  cases u i <;> cases u j <;> cases u k <;> decide

theorem row_correct (z : Bits) (b d : Bool) (j : ℕ) (u : TotalAssignment) :
    Clause.evalTotal u (row z b d j)=true ↔
      (d=true → ∃ i : Fin 3, u (copy z b j i)=(code (formula z) (j,i)).sign) := by
  cases d
  · simp only [row,ite_false,Bool.false_eq_true,Clause.evalTotal,Lit.evalTotal,
      Lit.pos,Lit.negVar,List.any_cons,List.any_nil]
    cases u (copy z b j 0) <;> simp
  simp only [row,ite_true,Clause.evalTotal,Lit.evalTotal,localLit,List.any_cons,List.any_nil,
    Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,or_false,true_implies]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro ⟨i,k⟩
  fin_cases i
  · exact .inl k
  · exact .inr (.inl k)
  exact .inr (.inr k)

theorem cat (p q : CNF) (u : TotalAssignment) :
    CNF.evalTotal u (p++q)=true ↔ CNF.evalTotal u p=true ∧ CNF.evalTotal u q=true := by
  rw [CNF.evalTotal,List.all_append,Bool.and_eq_true];rfl

def role (z : Bits) (b : Bool) (u : TotalAssignment) : Port → Bool :=
  fun i => read z u (b,i)
theorem unit_ok (z : Bits) (b d : Bool) (j : ℕ) (u : TotalAssignment) :
    CNF.evalTotal u (unit z b d j)=true ↔
    (d=true → ∃ i : Fin 3, u (copy z b j i)=(code (formula z) (j,i)).sign) ∧
      ∀ i : Fin 3, (u (aux z b j i false) ^^ u (aux z b j i true))=u (useVar z b d j i) := by
  have h (c : Clause) (g : CNF) : CNF.evalTotal u (c::g)=true ↔
      Clause.evalTotal u c=true ∧ CNF.evalTotal u g=true := iff_of_eq (Bool.and_eq_true _ _)
  rw [unit,h,row_correct,cat,cat]
  simp only [check,parity_correct]
  apply and_congr_right
  intro _
  exact ⟨fun p i => by fin_cases i;exact p.1.1;exact p.1.2;exact p.2,
    fun f => ⟨⟨f 0,f 1⟩,f 2⟩⟩

theorem half_ok (z : Bits) (b d : Bool) (u : TotalAssignment) :
    CNF.evalTotal u (half z b d)=true ↔ panel d (formula z) (span z) (role z b u) := by
  have h : CNF.evalTotal u (half z b d)=true ↔
      ∀ j<span z, CNF.evalTotal u (unit z b d j)=true := by
    simp only [CNF.evalTotal,List.all_eq_true,half,List.mem_flatMap,List.mem_range]
    exact ⟨fun p j l c v => p c ⟨j,l,v⟩,fun p c ⟨j,l,v⟩ => p j l c v⟩
  rw [h]
  simp_rw [unit_ok]
  exact ⟨fun f => ⟨fun j l => (f j l).1,fun j l => (f j l).2⟩,
    fun f j l => ⟨f.1 j l,f.2 j l⟩⟩

theorem truth (z : Bits) (d : Bool) (u : TotalAssignment) :
    CNF.evalTotal u (board z d)=true ↔ accepts d z u := by
  rw [board,cat,Overall.rows,cat,half_ok,half_ok]
  exact and_congr_right fun _ => ⟨fun h b => by cases b;exact h.1;exact h.2,
    fun h => ⟨h false,h true⟩⟩

end
end KnotRoundTrip.Next.Shore.Tandem
