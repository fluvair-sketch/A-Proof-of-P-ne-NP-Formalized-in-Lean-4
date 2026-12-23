import TripletLayout
import TripletJoint

/-! A physical 3-CNF spelling using distinct variables for all
the private positions. Four tautologies equalize the number of
unary literals whose positions depend on the panel side. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

open Tandem (parity parity_correct cat)

def field (z : Bits) (b : Bool) (j : ℕ) (i : Fin 3) (l : Fin 5) :=
  loc z (.inr (b,(j,i),l))
def addr (z : Bits) (j : ℕ) := loc z (.inl j)
def ref (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) :=
  if d then addr z (code (formula z) (j,i)).var else field z b j i 0
def oddZero (i j k : ℕ) : CNF :=
  [[.pos i,.negVar j,.negVar k],[.negVar i,.pos j,.negVar k],
    [.negVar i,.negVar j,.pos k],[.pos i,.negVar j,.negVar k]]
def constrain (d : Bool) (i j k : ℕ) := if d then parity i j k else oddZero i j k
def connection (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) :=
  parity (field z b j i 1) (field z b j i 2) (ref z b d j i)
def lock (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) :=
  constrain d (field z b j i 1) (field z b j i 3) (field z b j i 4)
def triple (z : Bits) (b d : Bool) (j : ℕ) (i : Fin 3) : CNF :=
  connection z b d j i ++ lock z b d j i
def lit (z : Bits) (b : Bool) (j : ℕ) (i : Fin 3) : Lit :=
  ⟨(code (formula z) (j,i)).sign,field z b j i 0⟩
def taut (i : ℕ) : Clause := [.pos i,.negVar i,.pos i]
def head (z : Bits) (b d : Bool) (j : ℕ) : Clause :=
  if d then [lit z b j 0,lit z b j 1,lit z b j 2] else taut (field z b j 0 0)
def pad (z : Bits) (b d : Bool) (j : ℕ) : CNF :=
  let t := taut (if d then field z b j 0 0 else addr z j)
  [t,t,t,t]
def row (z : Bits) (b d : Bool) (j : ℕ) : CNF :=
  head z b d j :: (pad z b d j ++
    (triple z b d j 0 ++ triple z b d j 1 ++ triple z b d j 2))
def half (z : Bits) (b d : Bool) : CNF := (List.range (Tandem.span z)).flatMap (row z b d)
def board (z : Bits) (d : Bool) :=
  Overall.base z ++ (half z false (Tandem.mode d false) ++ half z true (Tandem.mode d true))
def emit (d : Bool) (z : Bits) := (board z d).encode

theorem taut_ok (i : ℕ) (u : TotalAssignment) : Clause.evalTotal u (taut i)=true := by
  simp only [taut,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,List.any_cons,List.any_nil]
  cases u i <;> rfl

theorem constrained (d : Bool) (i j k : ℕ) (u : TotalAssignment) :
    CNF.evalTotal u (constrain d i j k)=true ↔ couple d (u i) (u j) (u k) := by
  cases d
  · simp only [constrain,Bool.false_eq_true,ite_false,oddZero,CNF.evalTotal,
      Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,
      List.any_cons,List.any_nil,List.all_cons,List.all_nil,couple]
    cases u i <;> cases u j <;> cases u k <;> decide
  rw [constrain,ite_eq_left rfl,parity_correct,couple]
  cases u i <;> cases u j <;> cases u k <;> decide
theorem head_ok (z : Bits) (b d : Bool) (j : ℕ) (u : TotalAssignment) :
    Clause.evalTotal u (head z b d j)=true ↔
      (d=true → ∃ i : Fin 3, u (field z b j i 0)=(code (formula z) (j,i)).sign) := by
  cases d
  · simp [head,taut_ok]
  simp only [head,ite_true,Clause.evalTotal,Lit.evalTotal,lit,List.any_cons,List.any_nil,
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

end
end KnotRoundTrip.Next.Shore.Triplet
