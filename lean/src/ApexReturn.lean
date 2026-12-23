import ApexControl

/-! The two complementary tail tickets work for every input and
both signs. The product prefix has exactly the old public unary
supports. No length or copy of the original source is a parameter. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def first (i : ℕ) : Bool := decide (i=0 ∨ i=1 ∨ i=4 ∨ i=6 ∨ 9≤ i)
def second (i : ℕ) : Bool := !first i

theorem first_ok (p q : Bool) (z : Bits) : safe p q z first := by
  constructor
  · simp [enabled,first]
  apply Overall.Expand.one_tail (Overall.Expand.typed z) (le_max_left _ _) rfl
  intro i t
  have l : 6≤ i := (le_max_left _ _).trans t
  simp [skip,first,show 9≤ i+3 by omega]
theorem second_ok (p q : Bool) (z : Bits) : safe p q z second := by
  constructor
  · simp [enabled,second,first]
  apply Overall.Expand.zero_tail (Overall.Expand.typed z) (le_max_left _ _) rfl
  intro i t
  have l : 6≤ i := (le_max_left _ _).trans t
  simp [skip,second,first,show 9≤ i+3 by omega]

theorem whole (k : Overall.clean z) (p q : Bool) (i : ℕ) (b : Bool)
    (l : i<Overall.N z → Overall.observed z i b) :
    ∃ u, CNF.evalTotal u (formula p q z)=true ∧ u i=b := by
  by_cases e : i<Overall.N z
  · let v := Function.update (Overall.best z) i b
    have ok : Overall.legal z v := by
      intro j h
      by_cases w : j=i
      · subst j;rw [show v i=b from Function.update_self _ _ _];exact l e
      rw [show v j = Overall.best z j from Function.update_of_ne w _ _]
      exact Overall.highest k j h
    exact ⟨_,combine ok (first_ok p q z),(ite_eq_left e).trans (Function.update_self _ _ _)⟩
  have f := Overall.highest k
  by_cases w : first (i-Overall.N z)=b
  · exact ⟨_,combine f (first_ok _ _ _),(ite_eq_right e).trans w⟩
  have j : second (i-Overall.N z)=b := by
    rw [second]
    exact (by decide : ∀ a b : Bool, a≠b → (!a)=b) _ _ w
  exact ⟨_,combine f (second_ok _ _ _),(ite_eq_right e).trans j⟩

theorem visible (p q : Bool) (z : Bits) (i : ℕ) (b : Bool) :
    Overall.supported (emit p q z) i b ↔
      Overall.clean z ∧ (i<Overall.N z → Overall.observed z i b) := by
  rw [emit,Overall.semantic (typed _ _ _)]
  constructor
  · rintro ⟨a,t,rfl⟩
    have l := ((reads _ _ _ _).mp t).1
    exact ⟨Overall.possible l,l i⟩
  exact fun u => whole u.1 p q i b u.2

theorem returns (p q : Bool) (x : Bits) :
    Overall.compress (emit p q (Overall.compress x)) = Overall.compress x := by
  refine Eq.trans ?_ (Overall.Expand.fixed_point true x)
  exact Overall.factors fun i b => (visible p q _ i b).trans (Overall.Expand.one_bit _ _ _ _).symm

theorem success (p q : Bool) (z : Bits) :
    emit p q z∈ThreeSAT.language ↔ Overall.clean z := by
  rw [emit,ThreeSAT.encode_mem_language_iff,and_iff_right (typed _ _ _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨u,t⟩
    exact Overall.possible ((reads _ _ _ _).mp t).1
  exact fun h => ⟨_,combine (Overall.highest h) (first_ok _ _ _)⟩

end
end KnotRoundTrip.Next.Shore.Apex.Gate
