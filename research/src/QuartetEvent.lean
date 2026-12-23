import QuartetPair

/-! Finite event counts on an arbitrary four-row window. Implication is monotone. With equal counts it is equivalence at every row, including repeated rows. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev Four := Fin 4
def ev (x y : Obs) (a b : Bool) := (Finset.univ : Finset Four).filter (fun r => x r=a ∧ y r=b)
theorem event (x y : Obs) (a b : Bool) : (ev x y a b).card = joint x y a b := by
  rw [ev,Finset.card_filter]
  have e (r) : (if x r=a ∧ y r=b then (1:ℕ) else 0) =
      (decide (x r=a ∧ y r=b)).toNat := by
    by_cases v : x r=a ∧ y r=b
    · rw [ite_eq_left v,decide_eq_true v];rfl
    rw [ite_eq_right v,decide_eq_false v];rfl
  simp only [Fin.sum_univ_succ,e,joint,ticks,add_zero,←add_assoc]
  rfl
theorem element {x y : Obs} {a b : Bool} {s : Four} :
    s ∈ ev x y a b ↔ x s=a ∧ y s=b := by simp [ev]

variable {x₁ x₂ x₃ x₄ : Obs} {b₁ b₂ b₃ b₄ : Bool}
def implies (x y : Obs) (a b : Bool) (v w : Obs) (c d : Bool) :=
  ∀ s, x s=a → y s=b → v s=c ∧ w s=d
theorem count_le (p : implies x₁ x₂ b₁ b₂ x₃ x₄ b₃ b₄) :
    joint x₁ x₂ b₁ b₂ ≤ joint x₃ x₄ b₃ b₄ := by
  rw [←event,←event]
  exact Finset.card_le_card (fun _ h => element.mpr (p _ (element.mp h).1 (element.mp h).2))
theorem full (p : implies x₁ x₂ b₁ b₂ x₃ x₄ b₃ b₄)
    (h : joint x₃ x₄ b₃ b₄ ≤ joint x₁ x₂ b₁ b₂) :
    implies x₃ x₄ b₃ b₄ x₁ x₂ b₁ b₂ := by
  rw [←event,←event] at h
  have e := Finset.eq_of_subset_of_card_le
    (fun _ u => element.mpr (p _ (element.mp u).1 (element.mp u).2)) h
  intro s a b
  exact element.mp (e.symm ▸ element.mpr ⟨a,b⟩ : s∈ev x₁ x₂ b₁ b₂)
theorem empty_iff (x y : Obs) (a b : Bool) :
    joint x y a b=0 ↔ ∀ i, x i=a → y i≠b := by
  rw [←event,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  simp only [element,not_and,ne_eq]

theorem occurrence (x y : Obs) (a b : Bool) (h : joint x y a b=1) :
    ∃! i, x i=a ∧ y i=b := by
  rw [←event] at h
  obtain ⟨s,u⟩ := Finset.card_eq_one.mp h
  refine ⟨s,element.mp (by rw [u];simp),fun r k => ?_⟩
  exact Finset.mem_singleton.mp (u ▸ element.mpr k : r∈({s} : Finset Four))

end
end KnotRoundTrip.Next.AnyTicket.Quartet
