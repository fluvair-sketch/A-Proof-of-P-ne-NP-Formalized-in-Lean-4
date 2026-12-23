import Complexitylib.SAT.Tseitin.Internal.Correctness
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi

/-! Select a single coordinate with four width-three clauses per
step. Position zero is the common switch. A row of m choices uses
only the fresh positions base+1,...,base+2m. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
abbrev W := List Bool
def flag (base i : ℕ) := if i=0 then 0 else base+2*i
def slot (base i : ℕ) := base+2*i+1
def box (t s n : ℕ) : CNF :=
  [[Lit.negVar t,Lit.pos s,Lit.pos n],
   [Lit.negVar s,Lit.pos t,Lit.pos t],
   [Lit.negVar n,Lit.pos t,Lit.pos t],
   [Lit.negVar s,Lit.negVar n,Lit.negVar n]]
def off (t : ℕ) : Clause := [Lit.negVar t,Lit.negVar t,Lit.negVar t]
def chain (b m : ℕ) : CNF :=
  (List.range m).flatMap (fun i => box (flag b i) (slot b i) (flag b (i+1))) ++ [off (flag b m)]

def next (t s n : Bool) :=
  (t=true → s=true ∨ n=true) ∧ (s=true → t=true) ∧
  (n=true → t=true) ∧ (s=true → n=false)

def valid (a : TotalAssignment) (b m : ℕ) :=
  a (flag b m)=false ∧
  ∀ i, i < m → next (a (flag b i)) (a (slot b i)) (a (flag b (i+1)))

theorem check (a : TotalAssignment) (t s n : ℕ) :
    CNF.evalTotal a (box t s n)=true ↔ next (a t) (a s) (a n) := by
  simp only [box,CNF.evalTotal,List.all_cons,List.all_nil,Clause.evalTotal,List.any_cons,
    List.any_nil,Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal]
  cases a t <;> cases a s <;> cases a n <;> simp [next]

theorem member {c : Clause} {b m : ℕ} :
    c∈chain b m ↔
      (∃ i < m, c∈box (flag b i) (slot b i) (flag b (i+1))) ∨ c=off (flag b m) := by
  simp [chain,List.mem_flatMap]

theorem law (a : TotalAssignment) (b m : ℕ) :
    CNF.evalTotal a (chain b m)=true ↔ valid a b m := by
  have end' : Clause.evalTotal a (off (flag b m))=true ↔ a (flag b m)=false := by
    simp [off,Clause.evalTotal]
  rw [CNF.evalTotal,List.all_eq_true]
  constructor
  · intro f
    refine ⟨end'.mp (f _ (member.mpr (.inr rfl))),fun i l => (check _ _ _ _).mp ?_⟩
    exact List.all_eq_true.mpr (fun c h => f c (member.mpr (.inl ⟨i,l,h⟩)))
  rintro ⟨last,h⟩ c v
  rcases member.mp v with ⟨i,l,u⟩|rfl
  · exact List.all_eq_true.mp ((check _ _ _ _).mpr (h i l)) c u
  exact end'.mpr last

theorem legal (b m : ℕ) : (chain b m).Is3CNF := by
  intro c h
  rcases member.mp h with ⟨i,_,v⟩|rfl
  · simp only [box,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl|rfl <;> rfl
  rfl

variable {a : TotalAssignment} {b m i j : ℕ}

theorem chosen (g : valid a b m) (v : a 0=true) :
    ∃ i : Fin m, a (slot b i.val)=true := by
  by_contra! no
  have on' (i : ℕ) (l : i ≤ m) : a (flag b i)=true := by
    induction i with
    | zero => simpa [flag] using v
    | succ i ih =>
      have e := (g.2 i l).1 (ih (by omega))
      exact e.resolve_left (by simpa using (no (⟨i,l⟩ : Fin m)))
  exact Bool.false_ne_true (g.1.symm.trans (on' m le_rfl))

theorem earlier (g : valid a b m) (lo : i ≤ j) (hi : j ≤ m)
    (v : a (flag b j)=true) : a (flag b i)=true := by
  induction j with
  | zero => simpa [Nat.eq_zero_of_le_zero lo] using v
  | succ j ih =>
    rcases lo.eq_or_lt with e|l
    · rwa [e]
    exact ih (by omega) (by omega) ((g.2 j hi).2.2.1 v)

theorem active (g : valid a b m) (u : i < m) (on' : a (slot b i)=true)
    (l : j ≤ m) : a (flag b j)=true ↔ j ≤ i := by
  have r := g.2 i u
  constructor
  · intro t
    by_contra! lt
    have no : a (flag b (i+1))=true := earlier g lt l t
    exact Bool.false_ne_true ((r.2.2.2 on').symm.trans no)
  exact fun h => earlier g h u.le (r.2.1 on')

theorem single (g : valid a b m) (u : i < m) (on' : a (slot b i)=true)
    (l : j < m) : a (slot b j)=true ↔ j=i := by
  constructor
  · intro k
    exact le_antisymm ((active g u on' l.le).mp ((g.2 j l).2.1 k))
       ((active g l k u.le).mp ((g.2 i u).2.1 on'))
  rintro rfl;exact on'

theorem sufficient (u : i < m)
    (mark : ∀ j, j ≤ m → (a (flag b j)=true ↔ j ≤ i))
    (pick : ∀ j, j < m → (a (slot b j)=true ↔ j=i)) : valid a b m := by
  refine ⟨Bool.eq_false_iff.mpr (mt (mark m le_rfl).mp (by omega)),fun j l => ?_⟩
  have e := mark j l.le
  have v := mark (j+1) l
  have y := pick j l
  rw [next,Bool.eq_false_iff,Ne,e,y,v]
  omega

theorem dark (b m : ℕ) : valid (fun _ => false) b m := by
  exact ⟨rfl,fun _ _ => by simp [next]⟩

end
end KnotRoundTrip.Next.Inside
