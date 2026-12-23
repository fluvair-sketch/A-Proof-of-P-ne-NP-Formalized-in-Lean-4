import PickInput

/-! A fixed cost three-literal block. Reversing polarity changes the
constant gates' truth tables only, not their absolute addresses. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

variable {f : ℕ → Block}
def bit (b : Bool) : BoolFormula := if b then tru else fls
def atom (p : Lit) : BoolFormula :=
  disj (conj (var (p.var+1)) (bit p.sign)) (conj (neg (var (p.var+1))) (bit (!p.sign)))
def piece (b : Block) := disj (atom b.first) (disj (atom b.second) (atom b.third))
def checkList (f : ℕ → Block) : ℕ → BoolFormula
  | 0 => tru
  | n+1 => conj (checkList f n) (piece (f n))

@[simp] theorem bit_size (b : Bool) : (bit b).size=1 := by cases b <;> rfl
@[simp] theorem atom_size (p : Lit) : (atom p).size=8 := by simp [atom,BoolFormula.size]
@[simp] theorem piece_size (p : Block) : (piece p).size=26 := by simp [piece,BoolFormula.size]
@[simp] theorem length (f : ℕ → Block) (n : ℕ) : (checkList f n).size=1+27*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [checkList,BoolFormula.size,ih,piece_size];omega

theorem atom_vars (p : Lit) : (atom p).vars={p.var+1} := by
  have g (b : Bool) : (bit b).vars=∅ := by cases b <;> rfl
  simp [atom,BoolFormula.vars,g]
theorem fits_time (v : bounded f n m) (l : m+1<w) :
    ∀ i∈(checkList f n).vars, i<w := by
  induction n with
  | zero => simp [checkList,BoolFormula.vars]
  | succ n ih =>
    intro i k
    have e (j : Lit) (u : j∈(f n).clause) : j.var+1<w := by
      have := v n (by omega) j u;omega
    simp only [checkList,piece,BoolFormula.vars,Finset.mem_union,atom_vars,Finset.mem_singleton] at k
    rcases k with u|rfl|rfl|rfl
    · exact ih (fun j b => v j (by omega)) i u
    all_goals apply e; simp [Block.clause]

def reading (w t : ℕ) : Bits := (Nat.toBits w t).drop 1
theorem unit_truth (p : Lit) : (atom p).eval (clockBit w t)=Lit.eval (reading w t) p := by
  have e : Assignment.get (reading w t) p.var=clockBit w t (p.var+1) := by
    simp only [Assignment.get,reading,clockBit,atBit,List.getElem?_drop,Nat.add_comm 1]
  rw [Lit.eval,e]
  simp only [atom,bit,BoolFormula.eval]
  cases p.sign <;> cases clockBit w t (p.var+1) <;> rfl
theorem piece_truth (b : Block) :
    (piece b).eval (clockBit w t)=Clause.eval (reading w t) b.clause := by
  simp [piece,BoolFormula.eval,unit_truth,Block.clause,Clause.eval]
theorem recognizes (f : ℕ → Block) (n w t : ℕ) :
    (checkList f n).eval (clockBit w t)=true ↔ satisfies f n (reading w t) := by
  induction n with
  | zero => simp [checkList,BoolFormula.eval,satisfies]
  | succ n ih =>
    rw [checkList,BoolFormula.eval,Bool.and_eq_true,ih,piece_truth]
    constructor
    · rintro ⟨a,b⟩ j v
      rcases Nat.lt_succ_iff_lt_or_eq.mp v with l|rfl
      · exact a j l
      exact b
    intro h
    exact ⟨fun j l => h j (by omega),h n (by omega)⟩

theorem budget_floor (n : ℕ) : 1024+28*n ≤ N (desc n) := by
  have g : (desc n).entries.length=64+n := by
    rw [desc];simp only [List.length_append,List.length_replicate]
    rfl
  have p (u : List Γw) : (u.flatMap Γw.encode).length=2*u.length := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [List.flatMap_cons,List.length_append,Γw.length_encode,ih,List.length_cons];omega
  have a (l : List DescEntry) :
      (l.flatMap fun e => e.syms 1++[Γw.blank]).length=19*l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,
        DescEntry.syms_length,ih];omega
  rw [N,short,pair_length,encodeDesc,p,TMDesc.syms]
  simp only [List.length_append,show (desc n).w=1 from rfl,a,g]
  omega

def arity (n : ℕ) := wires (desc n)
def circuit (f : ℕ → Block) (n : ℕ) := write (arity n) (checkList f n)

theorem room (n : ℕ) : n+1<arity n := by
  have := covered n
  unfold arity wires;omega
theorem measured (v : bounded f n n) :
    (circuit f n).WellFormed (Coast.Native.width (arity n)) ∧
    (circuit f n).encode.length≤(page n).length^3 ∧
    Models n (fun t => satisfies f n (reading (arity n) t)) (circuit f n) := by
  have e := fits_time v (room n)
  have l : 2≤arity n := by have := room n;omega
  obtain ⟨a,b,_⟩ := print l e
  refine ⟨a,b.trans ?_,?_⟩
  · rw [length,arity,(Coast.Native.sizes _).2.2.2.1]
    have m := budget_floor n
    obtain ⟨_,u⟩ := Coast.Native.fee (N:=N (desc n)) (by omega)
    refine le_trans (Coast.Table.mono ?_) u
    have s : 32≤Nat.sqrt (N (desc n)) := Nat.le_sqrt.mpr (by omega)
    have p := Nat.mul_le_mul_left (N (desc n)) s
    unfold Coast.Native.limit;omega
  intro t m a v
  dsimp only
  rw [←recognizes]
  exact machine n e _ _ _ _

end
end KnotRoundTrip.Next.Shore.Pick
