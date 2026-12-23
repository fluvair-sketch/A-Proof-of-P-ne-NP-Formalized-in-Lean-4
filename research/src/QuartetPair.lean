import QuartetRows

/-! Moment counts determine every pair of binary outcomes. Equality of the four counts is equivalent to a bijection between records preserving both observed bits, including repeated patterns. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev Obs := Fin 4 → Bool
def mass (x : Obs) (b : Bool) := ticks (fun i => decide (x i=b))
def joint (x y : Obs) (a b : Bool) :=
  ticks (fun i => decide (x i=a ∧ y i=b))

theorem prob (x y : Obs) : joint x y true true=ticks (fun i => x i && y i) := by
  have a (i) : decide (x i=true ∧ y i=true) = (x i && y i) := by
    cases x i <;> cases y i <;> simp
  simp only [joint,a]
theorem marginal (x : Obs) : mass x true=ticks (fun i => x i && x i) := by
  simp [mass]
theorem split_first (x y : Obs) (b : Bool) :
    joint x y false b + joint x y true b = mass y b := by
  have h (i) : (decide (x i=false ∧ y i=b)).toNat+
      (decide (x i=true ∧ y i=b)).toNat=(decide (y i=b)).toNat := by
    cases x i <;> simp
  dsimp only [joint,mass,ticks]
  have := h 0;have := h 1;have := h 2;have := h 3
  omega
theorem total (x : Obs) : mass x false+mass x true=4 := by
  have h (i) : (decide (x i=false)).toNat + (decide (x i=true)).toNat=1 := by
    cases x i <;> simp
  dsimp only [mass,ticks]
  have := h 0;have := h 1;have := h 2;have := h 3
  omega
theorem commute (x y : Obs) (a b : Bool) : joint x y a b=joint y x b a := by
  simp [joint,and_comm]
theorem split_second (x y : Obs) (a : Bool) :
    joint x y a false+joint x y a true=mass x a := by
  rw [commute,commute x _ _ true];exact split_first ..
theorem moments {x y u v : Obs} (a : mass x true=mass u true)
    (b : mass y true=mass v true) (c : joint x y true true=joint u v true true) :
    ∀ p q, joint x y p q=joint u v p q := by
  have := split_first x y true;have := split_first u v true
  have := split_second x y true;have := split_second u v true
  have := split_second x y false;have := split_second u v false
  have := total x;have := total u
  intro p q;cases p <;> cases q <;> omega

def counts (d : Deck) (i : ℕ) : Obs := fun n => read (d n) i
def due (i j : ℕ) := if shows i ∧ shows j then score (code i) (code j) else 0
theorem correct {d : Deck} (s : agree d (code i) (code j)) :
    joint (counts d i) (counts d j) true true = due i j := by
  rw [prob]
  by_cases a : shows i <;> by_cases b : shows j
  · simpa only [due,counts,read,a,b,true_and,ite_true,agree,count] using s
  all_goals simp [counts,read,a,b,due,ticks]
theorem same {d e : Deck}
    (a : agree d (code i) (code i)) (b : agree e (code i) (code i))
    (c : agree d (code j) (code j)) (f : agree e (code j) (code j))
    (p : agree d (code i) (code j)) (q : agree e (code i) (code j)) :
    ∀ r s, joint (counts d i) (counts d j) r s = joint (counts e i) (counts e j) r s := by
  have unary {x : ℕ} (y : agree d (code x) (code x)) (z : agree e (code x) (code x)) :
      mass (counts d x) true=mass (counts e x) true := by
    rw [marginal,marginal,←prob,←prob,correct y,correct z]
  exact moments (unary a b) (unary c f) ((correct p).trans (correct q).symm)

end
end KnotRoundTrip.Next.AnyTicket.Quartet
