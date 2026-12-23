import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Prefix tree estimate. A branch counts only if flipping a 1 to a
0 at its first difference offers at least q *distinct* members of S. -/
namespace KnotRoundTrip.Next.Fan
open Finset
open scoped Classical
noncomputable section

abbrev Block (n : ℕ) := Fin n → Bool
variable {n k j q : ℕ}

def dropAt (x y : Block n) (j : ℕ) : Prop :=
  (∃ i : Fin n, i.val=j ∧ x i=true ∧ y i=false) ∧
  ∀ i : Fin n, i.val<j → y i=x i

def lower (s : Finset (Block n)) (v : Block n) (j : ℕ) :=
  s.filter (fun w => dropAt v w j)
def rich (s : Finset (Block n)) (v : Block n) (k q : ℕ) :=
  (univ : Finset (Fin k)).filter (fun j => q≤(lower s v j.val).card)
def put (c : Bool) (v : Block n) : Block (n+1) := Fin.cons c v
def half (s : Finset (Block (n+1))) (c : Bool) : Finset (Block n) :=
  univ.filter (fun w => put c w∈s)

theorem drop_ne {x y : Block n} (h : dropAt x y j) : y≠x := by
  obtain ⟨⟨i,_,a,b⟩,_⟩ := h
  rintro rfl;rw [a] at b;contradiction

theorem put_single (c : Bool) : Function.Injective (@put n c) := by
  intro x y e
  funext i
  simpa [put] using congrFun e i.succ

theorem put_tail (v : Block (n+1)) : put (v 0) (Fin.tail v)=v :=
  Fin.cons_self_tail v

theorem front (a b : Bool) (v w : Block n) :
    dropAt (put a v) (put b w) 0 ↔ a=true ∧ b=false := by
  constructor
  · rintro ⟨⟨i,e,r,t⟩,_⟩
    have k : i=0 := Fin.ext e
    subst i
    simpa [put] using And.intro r t
  exact fun t => ⟨⟨0,rfl,by simpa [put] using t⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem later (a b : Bool) (v w : Block n) (j : ℕ) :
    dropAt (put a v) (put b w) (j+1) ↔ b=a ∧ dropAt v w j := by
  constructor
  · rintro ⟨⟨i,e,r,t⟩,pre⟩
    have eq : b=a := by simpa [put] using pre 0 (Nat.succ_pos j)
    refine ⟨eq,?_,fun i h => ?_⟩
    · cases i using Fin.cases with
      | zero => simp at e
      | succ i =>
        exact ⟨i,Nat.succ.inj e,by simpa [put] using And.intro r t⟩
    simpa [put] using pre i.succ (Nat.succ_lt_succ h)
  rintro ⟨rfl,⟨i,e,r,t⟩,pre⟩
  refine ⟨⟨i.succ,by simp [e],by simpa [put] using And.intro r t⟩,?_⟩
  intro i h
  cases i using Fin.cases with
  | zero => simp [put]
  | succ i => simpa [put] using pre i (Nat.lt_of_succ_lt_succ h)

theorem first_count (s : Finset (Block (n+1))) (a : Bool) (v : Block n) :
    (lower s (put a v) 0).card=if a then (half s false).card else 0 := by
  have e : lower s (put a v) 0 =
      if a then (half s false).image (put false) else ∅ := by
    ext w
    obtain ⟨b,u,rfl⟩ : ∃ b u, put b u=w := ⟨_,_,put_tail w⟩
    have head : ∀ u u' : Block n, put false u≠put true u' := by
      intro c d p;simpa [put] using congrFun p 0
    cases a <;> cases b <;> simp [lower,front,half,(put_single false).eq_iff,head]
  rw [e]
  cases a <;> simp [card_image_of_injective _ (put_single false)]

theorem next_count (s : Finset (Block (n+1))) (a : Bool) (v : Block n) (j : ℕ) :
    (lower s (put a v) (j+1)).card=(lower (half s a) v j).card := by
  have e : lower s (put a v) (j+1) = (lower (half s a) v j).image (put a) := by
    ext w
    obtain ⟨b,u,rfl⟩ : ∃ b u, put b u=w := ⟨_,_,put_tail w⟩
    by_cases eq : b=a
    · subst b
      simp [lower,half,later,(put_single a).eq_iff]
    have ne (w : Block n) : put a w ≠ put b u := by
      intro h;exact eq (by simpa [put] using (congrFun h 0).symm)
    simp [lower,later,eq,ne]
  rw [e,card_image_of_injective _ (put_single a)]

theorem split (s : Finset (Block (n+1))) (a : Bool) (v : Block n)
    (k : ℕ) (pos : 0<q) :
    (rich s (put a v) (k+1) q).card =
      (if a=true ∧ q≤(half s false).card then 1 else 0) + (rich (half s a) v k q).card := by
  simp only [rich,card_filter,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero,next_count,first_count]
  cases a <;> simp [show ¬q≤0 by omega]

theorem partition (s : Finset (Block (n+1))) :
    s=(half s false).image (put false) ∪ (half s true).image (put true) ∧
    Disjoint ((half s false).image (put false)) ((half s true).image (put true)) := by
  constructor
  · ext v
    constructor
    · intro h
      have r : Fin.tail v ∈ half s (v 0) := mem_filter.mpr ⟨mem_univ _,by rw [put_tail];exact h⟩
      have t : v∈(half s (v 0)).image (put (v 0)) := mem_image.mpr ⟨_,r,put_tail v⟩
      rw [mem_union]
      cases a : v 0 <;> rw [a] at t
      · exact Or.inl t
      exact Or.inr t
    intro h
    rcases mem_union.mp h with l|l <;>
      obtain ⟨a,k,rfl⟩ := mem_image.mp l <;> exact (mem_filter.mp k).2
  · rw [disjoint_left]
    intro v l r
    obtain ⟨u,_,e⟩ := mem_image.mp l
    obtain ⟨w,_,t⟩ := mem_image.mp r
    simpa [put] using congrFun (e.trans t.symm) 0

end
end KnotRoundTrip.Next.Fan
