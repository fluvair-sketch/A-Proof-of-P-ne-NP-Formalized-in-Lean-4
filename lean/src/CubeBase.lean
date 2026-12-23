import CubeDisconnect

/-! The unmodified elevator expansion has no obstruction to
path connectivity on *any* YES middle board. Each row clause involves
only one variable. A mixed assignment takes that whole clause from
one of two solutions, even in the shared mode. -/
namespace KnotRoundTrip.Next.Chambers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

def blend (k : ℕ) (a b : TotalAssignment) : TotalAssignment :=
  fun i => if i<k then b i else a i

variable {a b : TotalAssignment} {z : W}
theorem mixed (p : vertex (expand z) a) (q : vertex (expand z) b) (k : ℕ) :
    vertex (expand z) (blend k a b) := by
  refine ⟨fun i h => by simp [blend,p.1 i h,q.1 i h],?_⟩
  have u := p.2
  have v := q.2
  rw [CNF.evalTotal,List.all_eq_true] at u v ⊢
  intro c m
  obtain ⟨j,h⟩ := column z c m
  by_cases t : j<k
  · refine Eq.trans ?_ (v c m)
    exact Clause.evalTotal_eq_of_agree_internal _ fun l w =>
      ite_eq_left (show l.var<k by rw [h l w];exact t)
  refine Eq.trans ?_ (u c m)
  exact Clause.evalTotal_eq_of_agree_internal _ fun l w =>
    ite_eq_right (show ¬l.var<k by rw [h l w];exact t)

theorem connected_base (z : W) : connected (expand z) := by
  intro a b p q
  have steps (k : ℕ) : Path (expand z) a (blend k a b) := by
    induction k with
    | zero =>
      have e : blend 0 a b=a := by funext i;simp [blend]
      exact .step p (mixed p q _) ⟨0,fun i _ => congrFun e.symm i⟩
    | succ k ih =>
      refine .cat ih (.step (mixed p q k) (mixed p q _) ⟨k,?_⟩)
      intro i h
      simp only [blend,show i<k+1 ↔ i<k by omega]
  have e : blend (width (expand z)) a b=b := by
    funext i
    by_cases h : i<width (expand z)
    · exact ite_eq_left h
    exact (ite_eq_right h).trans ((p.1 i (le_of_not_gt h)).trans (q.1 i (le_of_not_gt h)).symm)
  exact e ▸ steps _

theorem base_answer (z : W) : IsPathConnected (Geo.cube (expand z)) ↔ asks z := by
  constructor
  · rintro ⟨p,h,_⟩
    exact (NameSwap.yes z).mpr ⟨_,(h.2 _ (Geo.round _)).2⟩
  intro h
  obtain ⟨a,u⟩ := (NameSwap.yes _).mp h
  exact Geo.join (connected_base z) (full u)

theorem comparison (s : Bool) (x : W) :
    IsPathConnected (Geo.cube (expand (NameSwap.panel x))) ∧
    (IsPathConnected (Geo.cube (boardAt s x)) ↔ x∉SAT.language) ∧
    (NameSwap.marked true x 0 ↔ ¬IsConnected (Geo.cube (boardAt s x))) ∧
    ¬NameSwap.marked false x 0 := by
  refine ⟨(base_answer _).mpr (NameSwap.panel_yes _),(Geo.topology s x).2.2,?_,?_⟩
  · rw [(NameSwap.exact_read _ _ _).1,(Geo.topology _ _).2.1];simp
  rw [(NameSwap.exact_read _ _ _).1];simp

end
end KnotRoundTrip.Next.Chambers
