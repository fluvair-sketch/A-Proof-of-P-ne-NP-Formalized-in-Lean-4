import PanelSemantics

/-! Keep any two marks. A retained data bit comes either directly from one mark or from the row of one and column of the other. No ordered pair can require two different data positions. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

variable {L : Layout n m} {p q : Port n m} {j : Lane} {r c : Fin m} {i k : Fin n}
def left (p : Port n m) (j : Lane) (r : Fin m) := p=row j r ∨ p=via j r
def name (L : Layout n m) (p q : Port n m) (i : Fin n) :=
  p=data i ∨ (∃ j, left p j (L i).1 ∧ q=col j (L i).2)
theorem not_col (j : Lane) (r c : Fin m) (p : Port n m) (v : left p j r) :
    p≠col j c := by
  rcases v with rfl|rfl <;> simp [row,via,col,bank]
theorem unique_name (u : name L p q i) (v : name L p q k) : i=k := by
  rcases u with h|⟨j,h,s⟩ <;> rcases v with g|⟨l,g,t⟩
  · exact Sum.inl.inj (h.symm.trans g)
  · rcases g with g|g <;> rw [h] at g <;> cases g
  · rcases h with h|h <;> rw [g] at h <;> cases h
  apply L.injective
  have C := s.symm.trans t
  simp only [col,bank,Sum.inr.injEq,Prod.mk.injEq] at C
  apply Prod.ext _ C.2.2
  rcases h with h|h <;> rcases g with g|g <;>
    have V := h.symm.trans g <;>
    simp [row,via,bank] at V <;> exact V.2
def prune (L : Layout n m) (p q : Port n m) (a : State n m) : State n m
  | .inl i => a (data i) && decide (name L p q i ∨ name L q p i)
  | .inr (.inl i) => a (bit i)
  | .inr (.inr (k,j,i)) => a (bank k j i) &&
    (if k=1 then decide (p=col j i ∨ q=col j i) else decide (left p j i ∨ left q j i))
variable {a : State n m}

theorem protected_mark {w : Port n m} (v : p=w ∨ q=w) : prune L p q a w = a w := by
  rcases w with i|i|⟨k,j,r⟩
  · change (a (data i) && decide (name L p q i ∨ name L q p i))=_
    have e : name L p q i ∨ name L q p i := v.imp Or.inl Or.inl
    rw [decide_eq_true e,Bool.and_true];rfl
  · rfl
  fin_cases k <;> rcases v with rfl|rfl <;>
    simp [prune,left,row,col,via,bank]

theorem still_relay (v : relay a) : relay (prune L p q a) := by
  intro j r u w
  change (a (row j r) && decide (left p j r ∨ left q j r))=true at u
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp u
  exact Bool.and_eq_true_iff.mpr ⟨v _ _ h w,g⟩
theorem still_target (t : target L a) : target L (prune L p q a) := by
  intro j i h g
  change (a (via j (L i).1) && decide (left p j (L i).1 ∨ left q j (L i).1))=true at h
  change (a (col j (L i).2) && decide (p=col j (L i).2 ∨ q=col j (L i).2))=true at g
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨g1,g2⟩ := Bool.and_eq_true_iff.mp g
  refine Bool.and_eq_true_iff.mpr ⟨t _ _ h1 g1,decide_eq_true ?_⟩
  rcases of_decide_eq_true h2 with r|r <;> rcases of_decide_eq_true g2 with c|c
  · exact (not_col _ _ _ _ r c).elim
  · exact .inl (.inr ⟨j,r,c⟩)
  · exact .inr (.inr ⟨j,r,c⟩)
  · exact (not_col _ _ _ _ r c).elim

theorem no_three (H : Sheet n) : avoids H (prune L p q a) := by
  intro e _ b
  have choice (j : Lane) : name L p q (atLane e j) ∨ name L q p (atLane e j) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (b j)).2
  have atMost (s t : Port n m) {i j : Lane}
      (hi : name L s t (atLane e i)) (hj : name L s t (atLane e j)) :
      i=j := (atLane e).injective (unique_name hi hj)
  rcases choice 0 with h|h <;> rcases choice 1 with g|g <;> rcases choice 2 with k|k <;>
    first | exact (show (0:Lane)≠1 by decide) (atMost _ _ h g)
          | exact (show (0:Lane)≠2 by decide) (atMost _ _ h k)
          | exact (show (1:Lane)≠2 by decide) (atMost _ _ g k)

theorem transfer {H : Sheet n} (G : Sheet n) (v : fits L H a) :
    fits L G (prune L p q a) :=
  ⟨v.1,v.2.1,still_relay v.2.2.1,still_target v.2.2.2.1,no_three _⟩

end
end KnotRoundTrip.Next.Shore.Panel
