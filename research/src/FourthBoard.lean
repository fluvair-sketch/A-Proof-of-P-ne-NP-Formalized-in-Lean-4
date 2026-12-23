import ArityResult
import TandemProblem

/-! Four public controls 0,1,2,3. The original side is 0. The tag is 1 and address 1001 has bits 2,4,5,3. Each source clause has a private directed chain. All controls occur only negatively. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

def datum (i : ℕ) := 6+5*i
def wire (j r : ℕ) := 6+5*j+(r+1)
def letter (z : W) (j : ℕ) (i : Fin 3) := Tandem.code (Tandem.formula z) (j,i)
def lit (z : W) (j : ℕ) (i : Fin 3) := (letter z j i).mapVar datum
def head : CNF := [[.negVar 2,.negVar 4,.negVar 4],[.negVar 2,.negVar 5,.negVar 5]]
def block (z : W) (j : ℕ) : CNF :=
  [[.negVar 0,.negVar 1,.pos (wire j 0)],
   [.negVar (wire j 0),.negVar 2,.pos (wire j 1)],
   [.negVar (wire j 1),.negVar 3,.pos (wire j 2)],
   [.negVar (wire j 2),lit z j 0,.pos (wire j 3)],
   [.negVar (wire j 3),lit z j 1,lit z j 2]]
def board (z : W) : CNF := head ++ (List.range (Tandem.span z)).flatMap (block z)
def text (z : W) := (board z).encode

def key (a : TotalAssignment) := (a 2=true → a 4=false) ∧ (a 2=true → a 5=false)
def high (a : TotalAssignment) := a 0=true ∧ a 1=true ∧ a 2=true ∧ a 3=true
def hit (a : TotalAssignment) (z : W) (j : ℕ) (i : Fin 3) :=
  a (datum (letter z j i).var)=(letter z j i).sign
def valid (a : TotalAssignment) (z : W) (j : ℕ) :=
  (a 0=true → a 1=true → a (wire j 0)=true) ∧
  (a (wire j 0)=true → a 2=true → a (wire j 1)=true) ∧
  (a (wire j 1)=true → a 3=true → a (wire j 2)=true) ∧
  (a (wire j 2)=true → hit a z j 0 ∨ a (wire j 3)=true) ∧
  (a (wire j 3)=true → hit a z j 1 ∨ hit a z j 2)
def ok (z : W) (a : TotalAssignment) := key a ∧ ∀ j<Tandem.span z, valid a z j

theorem typed (z : W) : (board z).Is3CNF := by
  intro c g
  rcases List.mem_append.mp g with g|g
  · simp only [head,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl <;> rfl
  obtain ⟨j,_,g⟩ := List.mem_flatMap.mp g
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl <;> rfl
theorem parse (a : TotalAssignment) (z : W) (j : ℕ) :
    CNF.evalTotal a (block z j)=true ↔ valid a z j := by
  simp only [block,CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_eq_true,
    Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,Lit.negVar,Lit.pos,lit,Lit.mapVar,
    Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,and_true,or_false,valid,hit]
  grind
theorem guards (a : TotalAssignment) : CNF.evalTotal a head=true ↔ key a := by
  simp only [head,CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_eq_true,
    Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,Lit.negVar,Bool.or_eq_true,
    beq_iff_eq,Bool.false_eq_true,and_true,or_false,key]
  grind
theorem actual (a : TotalAssignment) (z : W) : CNF.evalTotal a (board z)=true ↔ ok z a := by
  have h : CNF.evalTotal a (board z)=true ↔
      CNF.evalTotal a head=true ∧ ∀ i<Tandem.span z, CNF.evalTotal a (block z i)=true := by
    simp [board,CNF.evalTotal,List.all_flatMap,List.all_eq_true]
  simp only [h,guards,parse,ok]
theorem hard (v : ok z a) (t : high a) : Tandem.test z := by
  apply (Tandem.exact _).mp
  refine ⟨fun i => a (datum i),fun j l => ?_⟩
  obtain ⟨r,s,u,v,w⟩ := v.2 j l
  rcases v (u (s (r t.1 t.2.1) t.2.2.1) t.2.2.2) with p|p
  · exact ⟨0,p⟩
  rcases w p with d|d
  · exact ⟨1,d⟩
  exact ⟨2,d⟩

end
end KnotRoundTrip.Next.Fourth
