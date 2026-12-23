import CrossClock

/-! # An endogenous time coordinate: the next compulsory bit

If every table loses in the same depth experiment, the original loss
palette gives one color carrying every possible h-bit slot index. A
current report may know the past; if it is invariant under switching
the next, unrevealed bit, then the bit's contrast annihilates every
decoder of the report. The Gram matrix is exactly diagonal.
-/
namespace ForcedWalsh
open LossPalette
open scoped Classical
noncomputable section

abbrev Tape (h : ℕ) := Fin h → Bool
variable {h : ℕ}

def switch (j : Fin h) (b : Tape h) : Tape h := fun i => if i=j then !(b i) else b i

theorem twice (j : Fin h) : Function.Involutive (switch j) := by
  intro b;funext i;by_cases c : i=j <;> simp [switch,c]

def sign (j : Fin h) (b : Tape h) : Int := if b j then 1 else -1

theorem anti (j : Fin h) (b : Tape h) : sign j (switch j b) = -sign j b := by
  cases c : b j <;> simp [sign,switch,c]

theorem cancel (j : Fin h) (g : Tape h → Int) (fixed : ∀ b, g (switch j b) = g b) :
    ∑ b, sign j b * g b = 0 := by
  let e : Equiv (Tape h) (Tape h) := ⟨switch j,switch j,twice j,twice j⟩
  have q := e.sum_comp (fun b => sign j b * g b)
  change ∑ b, sign j (switch j b) * g (switch j b) = ∑ b, sign j b * g b at q
  simp_rw [anti,fixed,neg_mul,Finset.sum_neg_distrib] at q
  omega

theorem orthogonal (j k : Fin h) :
    ∑ b, sign j b * sign k b = if j=k then (2:Int)^h else 0 := by
  by_cases e : j=k
  · subst k;rw [ite_eq_left rfl]
    have sq (b : Tape h) : sign j b * sign j b = 1 := by cases c : b j <;> simp [sign,c]
    simp [sq,Tape]
  · rw [ite_eq_right e];apply cancel
    intro b;simp [sign,switch,Ne.symm e]

theorem invisible {I : Type} (j : Fin h) (obs : Tape h → I)
    (blind : ∀ a b, (∀ i < j, a i = b i) → obs a=obs b) (d : I → Int) :
    ∑ b, sign j b * d (obs b) = 0 := by
  apply cancel
  intro b;apply congrArg d;apply blind
  intro i le;simp [switch,ne_of_lt le]

theorem in_truth (j : Fin h) :
    2 * (∑ b, sign j b * (if b j then (1:Int) else 0)) = (2:Int)^h := by
  have one := orthogonal j j
  rw [ite_eq_left rfl] at one
  have z := cancel j (fun _ => (1:Int)) (fun _ => rfl)
  have eq (b : Tape h) : 2 * (sign j b * (if b j then (1:Int) else 0)) =
      sign j b * sign j b + sign j b * 1 := by
    cases c : b j <;> simp [sign,c]
  rw [Finset.mul_sum];simp_rw [eq];rw [Finset.sum_add_distrib,one,z,add_zero]

/-- Every row is an actual loss, not a guessed sign or a preferred answer. -/
theorem realized {C X : Type} (w : Run C (Tape h) X) (fails : ∀ d, ¬ w.wins d)
    {I : Type} (obs : Fin h → X → I)
    (reads : ∀ j a b u v, (w.showNode a).color=(w.showNode b).color →
      sole (w.showNode a) u → sole (w.showNode b) v →
      (∀ i < j, u i=v i) → obs j a=obs j b) :
    ∃ (c : C) (d : Tape h → C → Tape h) (t : Tape h → ℕ),
      (∀ b, marks w c b (d b) (t b)) ∧
      (∀ j, ∀ read : I → Int, ∑ b, sign j b * read (obs j (w.trace (d b) (t b))) = 0) ∧
      ∀ j k : Fin h, ∑ b, sign j b * sign k b = if j=k then (2:Int)^h else 0 := by
  obtain ⟨c,all⟩ := spectrum w fails
  choose d t used using all
  refine ⟨c,d,t,used,?_,orthogonal⟩
  intro j read
  refine invisible j (fun b => obs j (w.trace (d b) (t b))) ?_ read
  intro a b past
  exact reads j _ _ a b ((used a).2.1.trans (used b).2.1.symm) (used a).2.2.2 (used b).2.2.2 past
end
end ForcedWalsh
