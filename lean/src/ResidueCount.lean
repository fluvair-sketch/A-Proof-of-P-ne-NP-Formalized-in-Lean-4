import ResidueDeck

/-! A finite version of the probabilistic method with arbitrary
dependence between events. Vary one entire rectangle at a time.
Exchanging that coordinate with a fresh one is a bijection. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

abbrev Section (m : ℕ) := ∀ i : Fin m, Data i.val
variable {m n : ℕ}
def extend (p : Section m) : Deck :=
  fun j => if h : j < m then p ⟨j,h⟩ else fun _ => false

theorem extended (p : Section m) (i : Fin m) (y : Data i.val) :
    extend (Function.update p i y)=Function.update (extend p) i.val y := by
  funext j
  by_cases b : j=i.val
  · subst j
    rw [Function.update_self,extend,dite_eq_left i.isLt,Function.update_self]
  rw [Function.update_of_ne b,extend,extend]
  split
  · exact Function.update_of_ne (by intro e;exact b (congrArg Fin.val e)) _ _
  rfl

def trade (i : Fin m) (v : Section m × Data i.val) :=
  (Function.update v.1 i v.2,v.1 i)
theorem inverse (i : Fin m) : Function.Involutive (trade i) := by
  rintro ⟨p,y⟩
  simp only [trade,Function.update_self,Function.update_idem,Function.update_eq_self]

def reject (U : BooleanOracle) (m n : ℕ) :=
  (univ : Finset (Section m)).filter (fun p => ¬passes U n (extend p))

theorem horizontal (U : BooleanOracle) (i : Fin m) :
    (reject U m i.val).card * Fintype.card (Data i.val) =
    ∑ p : Section m, (univ.filter fun y : Data i.val =>
       ¬passes U i.val (Function.update (extend p) i.val y)).card := by
  let e : (Section m×Data i.val) ≃ (Section m×Data i.val) :=
    ⟨trade i,trade i,inverse i,inverse i⟩
  let F := fun v : Section m×Data i.val =>
    if ¬passes U i.val (extend v.1) then (1:ℕ) else 0
  have v : (∑ x, F x) = ∑ y, F (trade i y) := (Equiv.sum_comp e F).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at v
  simp only [F,trade,extended] at v
  rw [reject,card_filter,sum_mul]
  simp only [card_filter]
  rw [←v]
  apply sum_congr rfl
  intro p _
  by_cases j : passes U i.val (extend p) <;> simp [j]

theorem marginal (U : BooleanOracle) (n : ℕ) (a : n<m) :
    2^(n+1)*(reject U m n).card≤Fintype.card (Section m) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<Fintype.card (Data n) from Fintype.card_pos)
  rw [mul_assoc,horizontal U (⟨n,a⟩ : Fin m),mul_sum]
  calc
    _ ≤ ∑ _p : Section m, Fintype.card (Data n) :=
      sum_le_sum fun p _ => narrow U n (extend p)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

end
end KnotRoundTrip.Next.Residue
