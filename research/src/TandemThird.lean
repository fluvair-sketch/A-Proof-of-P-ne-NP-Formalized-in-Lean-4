import TandemBoards
import TandemThree

/-! The two panels can always be distinguished on a specific
triple if at least one block was printed. We write an individual
positive ticket without first solving the common problem. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

def base (f : ℕ → Block) : Core → Bool :=
  Sum.elim (fun _ => !(code f (0,0)).sign) (fun i => (code f i).sign)
def witness (f : ℕ → Block) (d : Bool) :=
  extend (base f) (reference d f) (fun _ => false)
theorem easy (f : ℕ → Block) (d : Bool) (n : ℕ) : panel d f n (witness f d) := by
  have old : clauses d f n (base f) := fun _ _ _ => ⟨0,rfl⟩
  have h := valid old (reference d f) (fun _ => false)
  exact ⟨h.1,fun j _ i => h.2 (j,i)⟩

def ticket (z : Bits) (d : Bool) :=
  write z (Overall.best z) (fun x => witness (formula z) (mode d x.1) x.2)
theorem passes (h : Overall.clean z) (d : Bool) :
    CNF.evalTotal (ticket z d) (board z d)=true := by
  rw [truth]
  refine ⟨Overall.transfer (Overall.highest h) (fun i l => keep l _ _),?_⟩
  rw [ticket,get]
  exact fun _ => easy _ _ _

def spot (z : Bits) (φ : CNF) :=
  let w := (code (formula z) (0,0)).sign
  triple φ (copy z true 0 0) (aux z true 0 0 false) (aux z true 0 0 true) w false (!w)
theorem different (h : Overall.clean z) (g : 0<span z) :
    spot z (board z true) ∧ ¬spot z (board z false) := by
  let w := (code (formula z) (0,0)).sign
  constructor
  · refine ⟨ticket z true,passes h _,?_,?_,?_⟩
    all_goals
      have e := get z (Overall.best z) (fun p => witness (formula z) (mode true p.1) p.2)
      first
      | exact congrFun e (true,.inl (.inr (0,0)))
      | exact congrFun e (true,.inr ((0,0),false))
      | exact (congrFun e (true,.inr ((0,0),true))).trans
          (show (false ^^ (!w)) = !w by simp)
  rintro ⟨u,k,x,y,t⟩
  have b := (((truth _ _ _).mp k).2 true).2 0 g 0
  change (u (aux z true 0 0 false) ^^ u (aux z true 0 0 true))=u (copy z true 0 0) at b
  rw [x,y,t] at b
  change (false ^^ (!w))=w at b
  cases w <;> simp at b

end
end KnotRoundTrip.Next.Shore.Tandem
