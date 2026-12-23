import DSelect
import Complexitylib.SAT.ThreeSAT.Headline
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! Data halves. At cell (i,j,l), the left half forbids the bit
opposite u and the right half forbids v itself. The two halves are
simultaneously passable on the positive control branch precisely
when u and v differ. Each variable has a zero-based unary index. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
abbrev Cell (k : ℕ) := Fin k × Fin k × Fin k
abbrev Data (k : ℕ) := Cell k → Bool
variable {k : ℕ}

def bit (l : Fin k) (b : Bool) : Fin (2*k) :=
  ⟨2*l.val + if b then 1 else 0,by split <;> omega⟩

theorem unique_bit {l r : Fin k} {a b : Bool} :
    bit l a=bit r b ↔ l=r ∧ a=b := by
  rw [Fin.ext_iff,bit,bit,Fin.ext_iff (a:=l)]
  cases a <;> cases b <;> simp <;> omega

theorem onto (u : Fin (2*k)) : ∃ (l : Fin k) (b : Bool), bit l b=u := by
  refine ⟨⟨u.val/2,by omega⟩,decide (u.val%2=1),Fin.ext ?_⟩
  simp only [bit,decide_eq_true_iff]
  split <;> omega

def forbidden (x : Cell k) (b : Bool) : Clause :=
  [Lit.negVar (slot 0 x.1.val),Lit.negVar (slot (2*k) x.2.1.val),
   Lit.negVar (slot (4*k) (bit x.2.2 b).val)]
def guardPad (x : Cell k) (b : Bool) : Clause :=
  [Lit.pos (slot (4*k) (bit x.2.2 (!b)).val), Lit.pos 0, Lit.negVar 0]
def insert (x : Cell k) (b : Bool) : CNF := [forbidden x b,guardPad x b]
def cells (k : ℕ) := (Finset.univ : Finset (Cell k)).toList
def half (u : Data k) : CNF := (cells k).flatMap (fun x => insert x (u x))
def last (k : ℕ) := 8*k+1
def finish (k : ℕ) : Clause := [Lit.negVar 0,Lit.pos (last k),Lit.pos (last k)]
def center (k : ℕ) : CNF :=
  chain 0 k ++ (chain (2*k) k ++ (chain (4*k) (2*k) ++
    List.replicate (k^3+1) (finish k)))
def left (u : Data k) := half (fun x => !(u x))
def formula (u v : Data k) : CNF := left u ++ (center k ++ half v)
def source (u v : Data k) := CNF.encode (formula u v)

theorem size (k : ℕ) : (cells k).length=k^3 := by
  simp [cells,Cell,Fintype.card_prod];ring
theorem population (k : ℕ) : Fintype.card (Data k)=2^(k^3) := by
  have h := size k
  rw [cells,Finset.length_toList,Finset.card_univ] at h
  simp [Data,Fintype.card_fun,h]

theorem at_cell {u : Data k} {c : Clause} :
    c∈half u ↔ ∃ x, c=forbidden x (u x) ∨ c=guardPad x (u x) := by
  simp [half,cells,List.mem_flatMap,insert]

theorem valid_half (u : Data k) : (half u).Is3CNF := by
  intro c h
  obtain ⟨x,rfl|rfl⟩ := at_cell.mp h <;> rfl

theorem center_mem {c : Clause} :
    c∈center k ↔ c∈chain 0 k ∨ c∈chain (2*k) k ∨
      c∈chain (4*k) (2*k) ∨ c=finish k := by
  simp [center,List.mem_replicate]

theorem exact3 (u v : Data k) : (formula u v).Is3CNF := by
  intro c h
  rw [formula,List.mem_append,List.mem_append] at h
  rcases h with a|a|a
  · exact valid_half _ _ a
  · rcases center_mem.mp a with t|t|t|rfl
    · exact legal 0 k _ t
    · exact legal (2*k) k _ t
    · exact legal (4*k) (2*k) _ t
    · rfl
  exact valid_half _ _ a

def ban (u : Data k) (a : TotalAssignment) :=
  ∀ x : Cell k, a (slot 0 x.1.val)=true → a (slot (2*k) x.2.1.val)=true →
    a (slot (4*k) (bit x.2.2 (u x)).val)=false

theorem half_ok (u : Data k) (a : TotalAssignment) :
    CNF.evalTotal a (half u)=true ↔ ban u a := by
  have test (x : Cell k) : Clause.evalTotal a (forbidden x (u x))=true ↔
      (a (slot 0 x.1.val)=true → a (slot (2*k) x.2.1.val)=true →
      a (slot (4*k) (bit x.2.2 (u x)).val)=false) := by
    simp only [forbidden,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal_negVar_internal]
    generalize a (slot 0 x.1.val)=b
    generalize a (slot (2*k) x.2.1.val)=c
    generalize a (slot (4*k) (bit x.2.2 (u x)).val)=d
    cases b <;> cases c <;> cases d <;> decide
  rw [CNF.evalTotal,List.all_eq_true]
  constructor
  · exact fun h x => (test x).mp (h _ (at_cell.mpr ⟨_,.inl rfl⟩))
  intro h c w
  obtain ⟨x,rfl|rfl⟩ := at_cell.mp w
  · exact (test x).mpr (h x)
  simp [guardPad,Clause.evalTotal]

theorem app (a : TotalAssignment) (u v : CNF) :
    CNF.evalTotal a (u++v)=(CNF.evalTotal a u && CNF.evalTotal a v) := List.all_append

theorem eval_center (k : ℕ) (a : TotalAssignment) :
    CNF.evalTotal a (center k)=true ↔
    valid a 0 k ∧ valid a (2*k) k ∧ valid a (4*k) (2*k) ∧
    (a 0=true → a (last k)=true) := by
  have h : CNF.evalTotal a (List.replicate (k^3+1) (finish k))=true ↔
      (a 0=true → a (last k)=true) := by
    simp only [CNF.evalTotal,List.all_eq_true,List.mem_replicate,finish,Clause.evalTotal]
    simp
    cases a 0 <;> cases a (last k) <;> simp
  simp only [center,app,Bool.and_eq_true,law,h]

theorem works (u v : Data k) (a : TotalAssignment) :
    CNF.evalTotal a (formula u v)=true ↔
    ban (fun x => !(u x)) a ∧
      (valid a 0 k ∧ valid a (2*k) k ∧ valid a (4*k) (2*k) ∧
        (a 0=true → a (last k)=true)) ∧ ban v a := by
  simp only [formula,left,app,Bool.and_eq_true,half_ok,eval_center]

theorem blank (u v : Data k) : ThreeSAT.Witness (source u v) [] := by
  refine ⟨⟨_,rfl,Nat.zero_le _,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (exact3 u v)⟩
  exact (works u v (fun _ => false)).mpr
    ⟨fun _ _ _ => rfl,⟨dark _ _,dark _ _,dark _ _,by simp⟩,fun _ _ _ => rfl⟩

theorem unequal (u v : Data k) {a : TotalAssignment} (h : CNF.evalTotal a (formula u v)=true)
    (on' : a 0=true) : u≠v := by
  obtain ⟨l,⟨p,q,r,_⟩,d⟩ := (works _ _ _).mp h
  obtain ⟨i,f⟩ := chosen p on'
  obtain ⟨j,g⟩ := chosen q on'
  obtain ⟨s,t⟩ := chosen r on'
  obtain ⟨h,b,rfl⟩ := onto s
  let x : Cell k := (i,j,h)
  have m := l x f g
  have n := d x f g
  change a (slot (4*k) (bit h (!(u x))).val)=false at m
  change a (slot (4*k) (bit h (v x)).val)=false at n
  rintro rfl
  rcases (by decide : ∀ p q : Bool, p=q ∨ p=(!q)) b (u x) with e|e
  · rw [e] at t;exact Bool.false_ne_true (n.symm.trans t)
  rw [e] at t;exact Bool.false_ne_true (m.symm.trans t)

end
end KnotRoundTrip.Next.Inside
