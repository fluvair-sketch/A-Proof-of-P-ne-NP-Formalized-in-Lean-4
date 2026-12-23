import SpotWitness

/-! Projection onto the printed middle task and one-coordinate
retractions, keeping every coordinate of the projected solution fixed.
All gates are on actual expanded formulas. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex trim zero)
open NameSwap (pivot pivot_spec)
open TapeCuts (skip)
open scoped Classical
noncomputable section

variable {s : Bool} {z : W} {a b : TotalAssignment}

def window (z : W) (i : ℕ) := cut z ≤ i ∧ i<cut z+n z
def keep (z : W) (k i : ℕ) := i<k ∨ window z i
def erase (z : W) (k : ℕ) (a : TotalAssignment) : TotalAssignment :=
  fun i => if keep z k i then a i else false

theorem shown (p : vertex (form s z) a) : vertex (expand z) (project z a) := by
  have h := ((NameSwap.evaluated _ _ _ _).mp ((semantics _ _ _).mp p.2).1).2.2
  exact Chambers.full h

theorem written (s : Bool) (p : vertex (expand z) b) :
    vertex (form s z) (write z b) ∧ project z (write z b)=b := by
  have bound := room s z
  constructor
  · refine ⟨fun i l => ?_,(crossed _ _ _).mpr p.2⟩
    have t : n z ≤ i-cut z := by omega
    rw [write,ite_eq_right (show ¬i<cut z by omega)]
    exact p.1 _ t
  have e : skip (cut z) (write z b)=b := by
    funext i;simp [skip,write]
  rw [project,e];exact Chambers.exact p

theorem high {i : ℕ} (l : i<n z) (a : TotalAssignment) (k : ℕ) :
    erase z k a (i+cut z)=a (i+cut z) :=
  ite_eq_left (.inr ⟨by omega,by omega⟩)

theorem low {i : ℕ} (l : i<cut z) (a : TotalAssignment) (k : ℕ) :
    erase z k a i=trim k a i := by
  simp [erase,keep,window,trim,not_le_of_gt l]

theorem same_projection (z : W) (a : TotalAssignment) (k : ℕ) :
    project z (erase z k a)=project z a := by
  funext i
  by_cases l : i<n z
  · rw [visible _ _ _ l,visible z a _ l,high l]
  simp only [project,trim,ite_eq_right l]

theorem still (p : vertex (form s z) a) (h : a 2=false) (k : ℕ) :
    vertex (form s z) (erase z k a) := by
  have t (i : ℕ) (e : a i=false) : erase z k a i=false := by simp [erase,e]
  refine ⟨fun i u => t i (p.1 i u),?_⟩
  rw [semantics,main,NameSwap.evaluated,t 2 h]
  obtain ⟨⟨r,d⟩,v,e⟩ := (NameSwap.evaluated s z (data z) a).mp
    ((semantics _ _ _).mp p.2).1
  have u : a 0=false ∧ a 1=false := by
    cases s
    · exact ⟨r,d.trans h⟩
    exact ⟨d.trans h,r⟩
  refine ⟨⟨?_,?_,?_⟩,fun bad => (Bool.false_ne_true bad).elim⟩
  · cases s <;> simp [NameSwap.tap,t _ u.1,t _ u.2]
  · have mid := Chambers.pivot_down (data z) (a:=skip 2 a) h v (k-2)
    rw [←Chambers.shift] at mid
    refine Eq.trans ?_ mid
    apply CNF.evalTotal_eq_of_agree_internal
    intro c hc l hl
    have le := ((Clause.var_le_maxVar hl).trans (CNF.clause_maxVar_le_maxVar hc)).trans
      (CNF.maxVar_le_encode_length _)
    have below : l.var+2<cut z := by
      rw [cut,NameSwap.off,(pivot_spec _).1];omega
    exact low below _ _
  refine Eq.trans ?_ e
  apply CNF.evalTotal_eq_of_agree_internal
  intro c hc l hl
  exact high (z:=z) (Nat.lt_succ_of_le (((Clause.var_le_maxVar hl).trans
    (CNF.clause_maxVar_le_maxVar hc)).trans (CNF.maxVar_le_encode_length _))) _ _

end
end KnotRoundTrip.Next.Spot
