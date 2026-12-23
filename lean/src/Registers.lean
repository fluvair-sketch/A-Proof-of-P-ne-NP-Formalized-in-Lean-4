import TableCost
import Mathlib.Tactic.FinCases

/-!
Three one-hot registers. The assignments that obey the common clauses
split into disjoint nonempty classes indexed by m^3 choices. Clause
length is exactly three, including repeated literals.
-/
namespace VerifierLift.Registers
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
variable {m : ℕ}

abbrev Row := Fin 3
abbrev Addr (m : ℕ) := Row → Fin m
abbrev Var (m : ℕ) := Row × (Fin m ⊕ Fin (m+1))
abbrev Rule (m : ℕ) := Row × (Bool ⊕ Fin m ⊕ Fin m × Fin m)

def pos (v : Var m) := ((Fintype.equivFin (Var m)) v).val
def lit (v : Var m) (b : Bool) : Lit := ⟨b,pos v⟩
def x (r : Row) (i : Fin m) : Var m := (r,.inl i)
def y (r : Row) (i : Fin (m+1)) : Var m := (r,.inr i)
def get (w : Word) (v : Var m) := Assignment.get w (pos v)

def clause : Rule m → Clause
  | (r,.inl false) => let a := lit (y (m:=m) r 0) true; [a,a,a]
  | (r,.inl true) => let a := lit (y r (Fin.last m)) false; [a,a,a]
  | (r,.inr (.inl i)) =>
      [lit (y r i.castSucc) false,lit (y r i.succ) true,lit (x r i) true]
  | (r,.inr (.inr (i,j))) =>
      [lit (x r i) false,lit (x r j) false,lit (x r i) (decide (i = j))]

def rules (m : ℕ) := (Finset.univ : Finset (Rule m)).toList
def base (m : ℕ) : CNF := (rules m).map clause

theorem base_ok (m : ℕ) : (base m).Is3CNF := by
  intro c hc
  obtain ⟨⟨r,(_|_)|i|⟨i,j⟩⟩,_,rfl⟩ := List.mem_map.mp hc <;> rfl

theorem all_rules (m : ℕ) (w : Word) : CNF.eval w (base m) = true ↔
    ∀ a : Rule m, Clause.eval w (clause a) = true := by
  simp [CNF.eval,base,rules,List.all_eq_true]

theorem begin_rule (r : Row) (w : Word) :
    Clause.eval w (clause (m:=m) (r,.inl false)) = true ↔ get w (y (m:=m) r 0) = true := by
  simp [clause,Clause.eval,Lit.eval,lit,get]

theorem end_rule (r : Row) (w : Word) :
    Clause.eval w (clause (m:=m) (r,.inl true)) = true ↔ get w (y r (Fin.last m)) = false := by
  simp [clause,Clause.eval,Lit.eval,lit,get]

theorem step_rule (r : Row) (i : Fin m) (w : Word) :
    Clause.eval w (clause (r,.inr (.inl i))) = true ↔
      get w (y r i.castSucc) = true → get w (y r i.succ) = true ∨ get w (x r i) = true := by
  simp only [clause,Clause.eval,List.any_cons,List.any_nil,Lit.eval,lit,get]
  cases Assignment.get w (pos (y r i.castSucc)) <;> simp

theorem two_rule (r : Row) (i j : Fin m) (w : Word) :
    Clause.eval w (clause (r,.inr (.inr (i,j)))) = true ↔
      get w (x r i) = true → get w (x r j) = true → i = j := by
  simp only [clause,Clause.eval,List.any_cons,List.any_nil,Lit.eval,lit,get]
  cases Assignment.get w (pos (x r i)) <;> cases Assignment.get w (pos (x r j)) <;> simp

def occupies (w : Word) (a : Addr m) := ∀ r, get w (x r (a r)) = true

theorem exists_pos {w : Word} (h : CNF.eval w (base m) = true) (r : Row) :
    ∃ i : Fin m, get w (x r i) = true := by
  have every := (all_rules _ _).mp h
  by_contra! no
  have path (k : ℕ) (hk : k < m+1) : get w (y (m:=m) r ⟨k,hk⟩) = true := by
    induction k with
    | zero => exact (begin_rule _ _).mp (every _)
    | succ k ih =>
      let i : Fin m := ⟨k,by omega⟩
      have t := (step_rule r i w).mp (every _) (ih (by omega))
      exact t.resolve_right (by simpa using no i)
  have stop := (end_rule (m:=m) r w).mp (every _)
  exact Bool.false_ne_true (stop.symm.trans (path m (by omega)))

theorem single {w : Word} (h : CNF.eval w (base m) = true) {a b : Addr m}
    (ha : occupies w a) (hb : occupies w b) : a = b := by
  funext r
  exact (two_rule r _ _ w).mp ((all_rules _ _).mp h _) (ha r) (hb r)

theorem exists_address {w : Word} (h : CNF.eval w (base m) = true) :
    ∃ a : Addr m, occupies w a := by
  exact Classical.axiomOfChoice (exists_pos h)

def setting (a : Addr m) : Var m → Bool
  | (r,.inl i) => decide (a r = i)
  | (r,.inr i) => decide (i.val ≤ (a r).val)

def exampleWord (a : Addr m) : Word :=
  List.ofFn fun i => setting a ((Fintype.equivFin (Var m)).symm i)

theorem example_get (a : Addr m) (v : Var m) : get (exampleWord a) v = setting a v := by
  have h : pos v < (exampleWord a).length := by
    rw [exampleWord,List.length_ofFn]
    exact (Fintype.equivFin (Var m) v).isLt
  rw [get,Assignment.get,List.getElem?_eq_getElem h,Option.getD_some]
  simp only [exampleWord,List.getElem_ofFn]
  exact congrArg (setting a) ((Fintype.equivFin (Var m)).symm_apply_apply v)

theorem works (a : Addr m) : CNF.eval (exampleWord a) (base m) = true ∧
    occupies (exampleWord a) a := by
  refine ⟨(all_rules _ _).mpr ?_,fun r => by rw [example_get];simp [setting,x]⟩
  rintro ⟨r,(_|_)|i|⟨i,j⟩⟩
  · rw [begin_rule,example_get];simp [y,setting]
  · rw [end_rule,example_get];simp [y,setting]
  · rw [step_rule,example_get,example_get,example_get]
    simp [x,y,setting]
    omega
  · rw [two_rule,example_get,example_get]
    simp [x,setting]
    exact fun h k => h.symm.trans k

theorem var_size (m : ℕ) : Fintype.card (Var m) = 6*m + 3 := by
  simp only [Var,Row,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  omega

theorem number_rules (m : ℕ) : (base m).length = 3*(2+m+m*m) := by
  simp only [base,List.length_map,rules,Finset.length_toList,Finset.card_univ,Rule,Row,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
  ring

theorem pos_bound (v : Var m) : pos v ≤ 6*m+2 := by
  have h : pos v < Fintype.card (Var m) := (Fintype.equivFin (Var m) v).isLt
  rw [var_size] at h
  exact Nat.le_of_lt_succ h

end
end VerifierLift.Registers
