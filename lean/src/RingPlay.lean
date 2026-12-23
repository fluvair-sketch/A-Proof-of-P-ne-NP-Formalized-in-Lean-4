import OpenRail

/-! # Two finite, fully closed histories, not two cut-open ledgers

The two endpoint slots of a return edge always have equal values within
one finite assignment. Choosing which endpoint to trust is the only
operation distinguishing the assignments. The unique discrepant edge is
picked after the current question, with no future information.
-/
namespace RingPlay
open OpenRail TwistSeal

def color (i : ℤ) (a : Bool) := a ^^ decide (i%2 = 1)
def inside (n : ℕ) (i : ℤ) := -(n:ℤ) ≤ i ∧ i ≤ (n:ℤ)

theorem reverse (n : ℕ) (a : Bool) : color (-(n:ℤ)) (!a) = !color n a := by
  have e : decide ((-(n:ℤ))%2 = 1) = decide ((n:ℤ)%2 = 1) := decide_eq_decide.mpr (by omega)
  rw [color,color,e]
  cases a <;> cases decide ((n:ℤ)%2=1) <;> rfl

theorem adjacent (i : ℤ) (a : Bool) : color (i+1) a = !color i a := by
  have e : decide ((i+1)%2=1) = !decide (i%2=1) := by
    by_cases h : i%2=1
    · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
    · rw [decide_eq_false h,decide_eq_true (by omega)];rfl
  rw [color,color,e];cases a <;> cases decide (i%2=1) <;> rfl

def seam (q : Mask) (s : Seed) (n : ℕ) (b a : Bool) :=
  if color n a = b then edge q s n a else edge q s (-(n:ℤ)-1) (!a)

def wire (q : Mask) (s : Seed) (n : ℕ) (b : Bool) (i : ℤ) : Rail := fun a =>
  if i=n then seam q s n b a else
  if i= -(n:ℤ)-1 then seam q s n b (!a) else edge q s i a

def logLine (q : Mask) (s : Seed) (n : ℕ) (b : Bool) (i : ℤ) (a : Bool) : Star :=
  (wire q s n b (i-1) a,rung q s i,wire q s n b i a)

def Valid (n : ℕ) (b : Bool) (x : ℤ → Rail) (r : ℤ → Bool) :=
  (∀ a, x n a = x (-(n:ℤ)-1) (!a)) ∧
    ∀ i, inside n i → ∀ a, color i a = b → law x r i a

theorem closed (q : Mask) (s : Seed) (n : ℕ) (b a : Bool) :
    wire q s n b n a = wire q s n b (-(n:ℤ)-1) (!a) := by
  unfold wire
  rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_left rfl,Bool.not_not]

/-- On the ordinary edges both sides already agree. On the return they
agree exactly on the lane prescribed by q, and nowhere else. -/
theorem one_difference (q : Mask) (s : Seed) (n : ℕ) (hn : 0<n) (a : Bool) :
    wire q s n false n a = wire q s n true n a ↔ a = q n := by
  have e := one_closure q s n hn a
  unfold wire
  rw [ite_eq_left rfl,ite_eq_left rfl]
  unfold seam
  cases color (n:ℤ) a
  · simpa using e
  · simpa [eq_comm] using e

theorem kept (q : Mask) (s : Seed) {n : ℕ} (hn : 0<n) (b a : Bool) (ha : a=q n) :
    seam q s n b a = edge q s n a ∧ seam q s n b a = edge q s (-(n:ℤ)-1) (!a) := by
  have e := (one_closure _ s _ hn _).mpr ha
  unfold seam
  split <;> simp [e]

theorem line (q : Mask) (s : Seed) {n : ℕ} (hn : 0<n) (b : Bool) (i : ℤ) (a : Bool)
    (hi : inside n i) (okR : i=n → color i a=b ∨ a=q n)
    (okL : i= -(n:ℤ) → color i a=b ∨ (!a)=q n) :
    logLine q s n b i a = star q s i a := by
  have lo := hi.1
  have up := hi.2
  have prev : wire q s n b (i-1) a = edge q s (i-1) a := by
    unfold wire
    rw [ite_eq_right (by omega)]
    split
    next h =>
      have eq : i= -(n:ℤ) := by omega
      rw [h]
      rcases okL eq with e|e
      · have other : color (n:ℤ) (!a) ≠ b := by
          intro t
          have sym := reverse n (!a)
          rw [Bool.not_not,t,← eq,e] at sym
          cases b <;> cases sym
        unfold seam
        rw [ite_eq_right other,Bool.not_not]
      · simpa using (kept q s hn b (!a) e).2
    next => rfl
  have after : wire q s n b i a = edge q s i a := by
    unfold wire
    split
    next e =>
      rcases okR e with k|k
      · rw [e] at k ⊢
        exact ite_eq_left k
      · rw [e];exact (kept q s hn b a k).1
    next => rw [ite_eq_right (by omega)]
  exact Prod.ext prev (Prod.ext rfl after)

theorem valid (q : Mask) (s : Seed) (n : ℕ) (hn : 0<n) (b : Bool) :
    Valid n b (wire q s n b) (rung q s) := by
  refine ⟨closed q s n b,?_⟩
  intro i hi a e
  change pass i a (logLine q s n b i a)
  rw [line q s hn b i a hi (fun _ => Or.inl e) (fun _ => Or.inl e)]
  exact local_pass _ _ _ _

theorem no_joint {n : ℕ} {x : ℤ → Rail} {r : ℤ → Bool} (l : Valid n false x r)
    (h : Valid n true x r) : False := by
  refine twisted (r:=r) ?_ l.1
  intro i lo hi a
  cases e : color i a
  · exact l.2 i ⟨lo,hi⟩ a e
  · exact h.2 i ⟨lo,hi⟩ a e
end RingPlay
