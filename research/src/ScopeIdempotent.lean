import ScopeReverse

/-! The unary question word is a complete invariant of the solution relation, including the unsatisfiable case. The first and every later round use exactly the same middle word. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

theorem transport (h : same φ ψ) : same (raw n φ) (raw n ψ) := by
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [actual,actual,h]
theorem stable (a : φ.Is3CNF) (b : ψ.Is3CNF) (h : same φ ψ) : middle φ=middle ψ := by
  rw [middle,middle,semantic_width h,board,board]
  apply Overall.factors
  intro i d
  rw [Overall.semantic (typed _ a),Overall.semantic (typed _ b)]
  exact exists_congr fun w => and_congr (by rw [transport h w]) Iff.rfl
theorem quotient (a : φ.Is3CNF) (b : ψ.Is3CNF) :
    middle φ=middle ψ ↔ same φ ψ := by
  refine ⟨fun h w => ?_,stable a b⟩
  rw [←returns a w,h,returns b w]
theorem idempotent (a : φ.Is3CNF) : middle (back (middle φ))=middle φ :=
  stable (type_back _) a (returns a)

def reverse (d : Bool) (z : W) : CNF := if d then (back z).reverse else back z
theorem reverses (d : Bool) (z : W) : same (reverse d z) (back z) := by
  intro a
  cases d
  · rfl
  apply Bool.eq_iff_iff.mpr
  simp [reverse,CNF.evalTotal,List.all_eq_true]
theorem type_reverse (d : Bool) (z : W) : (reverse d z).Is3CNF := by
  intro c h
  apply type_back z
  cases d
  · exact h
  simpa [reverse] using h
def run (φ : CNF) : List Bool → CNF
  | [] => φ
  | d::l => run (reverse d (middle φ)) l
theorem repeated (a : φ.Is3CNF) (l : List Bool) :
    (run φ l).Is3CNF ∧ same (run φ l) φ ∧ middle (run φ l)=middle φ := by
  induction l generalizing φ with
  | nil => exact ⟨a,fun _ => rfl,rfl⟩
  | cons d l ih =>
    obtain ⟨v,f,_⟩ := ih (type_reverse d (middle φ))
    have t : same (run φ (d::l)) φ :=
      fun w => (f w).trans ((reverses d _ w).trans (returns a w))
    exact ⟨v,t,stable v a t⟩

theorem invariant {Y : Type} (obs : CNF → Y)
    (ext : ∀ F G, F.Is3CNF → G.Is3CNF → same F G → obs F = obs G) :
    ∃ R : W → Y, ∀ F, F.Is3CNF → R (middle F) = obs F :=
  ⟨fun z => obs (back z),fun _ h => ext _ _ (type_back _) h (returns h)⟩

end
end KnotRoundTrip.Next.Scope
