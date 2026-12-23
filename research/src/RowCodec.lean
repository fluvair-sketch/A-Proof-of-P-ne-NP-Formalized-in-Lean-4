import Protected
import Complexitylib.Classes.P.Iterate

/-!
# Fixed-width alphabet operations in the library's FP

Only the first two symbol codes are inspected by a local table. The
number of states is fixed before the input is supplied.
-/
namespace RowCodec
open Complexity
abbrev Bits := List Bool

def symbol {m : ℕ} (a : Fin m) : Bits :=
  List.ofFn fun i : Fin (m+1) => decide (i.val = a.val)

@[simp] theorem width {m : ℕ} (a : Fin m) : (symbol a).length = m+1 := by simp [symbol]

theorem symbol_injective {m : ℕ} : Function.Injective (@symbol m) := by
  intro a b e
  have eq := congrArg (fun l => l[a.val]?) e
  have ha : a.val < m+1 := by omega
  simp only [symbol,List.getElem?_ofFn,ha,dite_eq_left,Option.some.injEq] at eq
  apply Fin.ext
  simpa using eq

def flat {m : ℕ} (l : List (Fin m)) := l.flatMap symbol
@[simp] theorem flat_cons {m : ℕ} (a : Fin m) (as : List (Fin m)) :
    flat (a::as) = symbol a ++ flat as := rfl
@[simp] theorem flat_nil {m : ℕ} : flat ([] : List (Fin m)) = [] := rfl

theorem size {m : ℕ} (l : List (Fin m)) : (flat l).length = l.length*(m+1) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [flat_cons,List.length_append,width,ih,List.length_cons,Nat.succ_mul];omega

def step {m : ℕ} (op : Fin m → Fin m → Fin m) : List (Fin m) → List (Fin m)
  | [] => []
  | [_] => []
  | a :: b :: l => op a b :: step op (b :: l)

@[simp] theorem step_nil {m : ℕ} (op : Fin m → Fin m → Fin m) : step op [] = [] := rfl
@[simp] theorem step_one {m : ℕ} (op : Fin m → Fin m → Fin m) (a : Fin m) : step op [a] = [] := rfl
@[simp] theorem step_two {m : ℕ} (op : Fin m → Fin m → Fin m) (a b : Fin m) (l : List (Fin m)) :
    step op (a::b::l) = op a b :: step op (b::l) := rfl

open scoped Classical
noncomputable section
variable {m : ℕ}

private def readPair (op : Fin m → Fin m → Fin m) (w : Bits) : Bits :=
  if h : ∃ a : Fin m × Fin m, w = symbol a.1 ++ symbol a.2 then
    symbol (op h.choose.1 h.choose.2)
  else []

def block (op : Fin m → Fin m → Fin m) (w : Bits) := readPair op (w.take (2*(m+1)))

theorem block_length (op : Fin m → Fin m → Fin m) (w : Bits) : (block op w).length ≤ m+1 := by
  unfold block readPair
  split <;> simp

theorem block_fp (op : Fin m → Fin m → Fin m) : block op ∈ FP := by
  have take : (fun w : Bits => w.take (2*(m+1))) ∈ FP :=
    take_mem_FP id_mem_FP (UnaryFn.const _)
  exact mem_FP_of_bounded_key take (L:=2*(m+1)) (fun w => by simp) (readPair op)

private theorem short (op : Fin m → Fin m → Fin m) (w : Bits) (h : w.length ≤ m+1) :
    block op w = [] := by
  unfold block readPair
  split
  · rename_i e
    obtain ⟨a,ea⟩ := e
    have sz := congrArg List.length ea
    simp only [List.length_take,List.length_append,width] at sz
    omega
  · rfl

theorem block_nil (op : Fin m → Fin m → Fin m) : block op [] = [] := short op [] (by simp)
theorem block_one (op : Fin m → Fin m → Fin m) (a : Fin m) : block op (flat [a]) = [] :=
  short op _ (by simp)

theorem block_two (op : Fin m → Fin m → Fin m) (a b : Fin m) (l : List (Fin m)) :
    block op (flat (a::b::l)) = symbol (op a b) := by
  have sz : (symbol a ++ symbol b).length = 2*(m+1) := by simp [two_mul]
  have take : (flat (a::b::l)).take (2*(m+1)) = symbol a ++ symbol b := by
    rw [flat_cons,flat_cons,← List.append_assoc,← sz,List.take_left]
  unfold block
  rw [take]
  have has : ∃ c : Fin m × Fin m, symbol a ++ symbol b = symbol c.1 ++ symbol c.2 := ⟨(a,b),rfl⟩
  unfold readPair
  rw [dite_eq_left has]
  have h := has.choose_spec
  have eq : a = has.choose.1 := symbol_injective (List.append_inj_left h (by simp))
  have et : b = has.choose.2 := symbol_injective (List.append_inj_right h (by simp))
  exact congrArg symbol (congrArg₂ op eq.symm et.symm)
end

/-- A fixed pair of code words, selected separately at each input bit. -/
theorem flatMap_mem_FP (f : Bool → Bits) : (fun w : Bits => w.flatMap f) ∈ FP := by
  let n := max (f false).length (f true).length
  have bound (t : Bits) : (t.flatMap f).length ≤ n*t.length := by
    induction t with
    | nil => simp
    | cons a t ih =>
      have le : (f a).length ≤ n := by cases a <;> simp [n]
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  let read := fun z : Bits => pairSnd (pairFst z)
  have readP : read ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  refine recFold_mem_FP_of_bound (g:=fun _ t => t.flatMap f)
    (Cobham.appendFn_mem_FP (constFn_mem_FP (f false)) readP)
    (Cobham.appendFn_mem_FP (constFn_mem_FP (f true)) readP)
    (constFn_mem_FP []) (constFn_mem_FP []) id_mem_FP
    (fun _ => rfl) (fun z t => by simp [read]) (fun z t => by simp [read])
    ((PolyBound.const n).mul PolyBound.id) ?_
  exact fun _ t ht => (bound t).trans (Nat.mul_le_mul_left n ht.length_le)
end RowCodec
