import SingleApex

/-! The mode bit is optional information of the expansion.
No prefix site leaks it. The two tail assignments also work
at a fixed switch, so no remote source is needed to fill them. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

theorem first_ok (z : Bits) (b : Bool) : safe z b Gate.first := by
  refine ⟨?_,(Gate.first_ok false false z).2⟩
  simp [enabled,Gate.first]
theorem second_ok (z : Bits) (b : Bool) : safe z b Gate.second := by
  refine ⟨?_,(Gate.second_ok false false z).2⟩
  simp [enabled,Gate.second,Gate.first]
theorem works (z : Bits) (b d : Bool) : safe z b (Gate.side d) := by
  cases d
  · exact second_ok z b
  exact first_ok z b

theorem whole (g : Overall.clean z) (i : ℕ) (d : Bool)
    (l : i<Overall.N z → Overall.observed z i d) :
    ∃ u, CNF.evalTotal u (formula z)=true ∧ u i=d := by
  by_cases e : i<Overall.N z
  · let v := Function.update (Overall.best z) i d
    have ok : Overall.legal z v := by
      intro j h
      by_cases w : j=i
      · subst j;rw [show v i=d from Function.update_self _ _ _];exact l e
      rw [show v j = Overall.best z j from Function.update_of_ne w _ _]
      exact Overall.highest g j h
    exact ⟨_,combine ok (first_ok z false),(ite_eq_left e).trans (Function.update_self _ _ _)⟩
  have u := Overall.highest g
  obtain ⟨j,q⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt e)
  rw [q]
  cases j with
  | zero => exact ⟨_,combine u (first_ok z d),by rw [Nat.zero_add,flag]⟩
  | succ j =>
    by_cases s : Gate.first j=d
    · exact ⟨_,combine u (first_ok z d),(Overall.Expand.joins z _ _ _).trans s⟩
    have w : Gate.second j=d :=
      (by decide : ∀ a b : Bool, a≠b → (!a)=b) _ _ s
    exact ⟨_,combine u (second_ok z d),(Overall.Expand.joins z _ _ _).trans w⟩

theorem visible (z : Bits) (i : ℕ) (b : Bool) :
    Overall.supported (emit z) i b ↔
      Overall.clean z ∧ (i<Overall.N z → Overall.observed z i b) := by
  rw [emit,Overall.semantic (shape _)]
  constructor
  · rintro ⟨a,t,rfl⟩
    have l := ((reads _ _).mp t).1
    exact ⟨Overall.possible l,l i⟩
  exact fun u => whole u.1 i b u.2

theorem returns (x : Bits) : Overall.compress (emit (Overall.compress x)) = Overall.compress x := by
  refine Eq.trans ?_ (Overall.Expand.fixed_point true x)
  exact Overall.factors fun i b => (visible _ i b).trans (Overall.Expand.one_bit _ _ _ _).symm
theorem success (z : Bits) : emit z∈ThreeSAT.language ↔ Overall.clean z := by
  rw [emit,ThreeSAT.encode_mem_language_iff,and_iff_right (shape _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨u,t⟩
    exact Overall.possible ((reads _ _).mp t).1
  exact fun h => ⟨_,combine (Overall.highest h) (first_ok z false)⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single
