import KnotThree
import Mathlib.Tactic.Abel

/-! Instantiate both hypotheses of the single-cycle test on actual
prefix differences, with zero as the root. The zero column of X cancels
from J_i-J_{p i} exactly. No division or averaging is performed. -/
namespace KnotRoundTrip.Three
open scoped Classical
noncomputable section
variable {n : ℕ}

def pref (v : V (Fin (n+1))) (i : Fin (n+1)) :=
  ∑ j, if j.val ≤ i.val then v j else 0

def CycleOrder (c : Equiv.Perm (Fin (n+1))) :=
  c 0=Fin.last n ∧ ∀ i : Fin n, c i.succ=i.castSucc

theorem first (v : V (Fin (n+1))) : pref v 0=v 0 := by
  have z (j : Fin (n+1)) : j.val ≤ (0 : Fin (n+1)).val ↔ j=0 := by
    exact ⟨fun h => Fin.ext (Nat.eq_zero_of_le_zero h),fun h => h ▸ le_rfl⟩
  simp only [pref,z,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem final_sum (v : V (Fin (n+1))) : pref v (Fin.last n)=∑ j, v j := by
  have hit (j : Fin (n+1)) : j.val ≤ (Fin.last n).val := Nat.le_of_lt_succ j.isLt
  simp only [pref,ite_eq_left (hit _)]

theorem increase (v : V (Fin (n+1))) (i : Fin n) :
    pref v i.succ=pref v i.castSucc+v i.succ := by
  have e (j : Fin (n+1)) :
      (if j.val ≤ i.succ.val then v j else 0) =
      (if j.val ≤ i.castSucc.val then v j else 0)+(if j=i.succ then v j else 0) := by
    have step : i.succ.val=i.castSucc.val+1 := rfl
    by_cases h : j.val ≤ i.castSucc.val
    · rw [ite_eq_left h,ite_eq_left (by omega),ite_eq_right (by omega),add_zero]
    by_cases t : j=i.succ
    · rw [ite_eq_right h,ite_eq_left t,ite_eq_left (by omega),zero_add]
    rw [ite_eq_right h,ite_eq_right t,ite_eq_right (by omega),zero_add]
  simp only [pref,e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem primitive {c : Equiv.Perm (Fin (n+1))} (order : CycleOrder c)
    (v : V (Fin (n+1))) (h : ∑ i, v i=0) : edge c (pref v)=v := by
  funext i
  induction i using Fin.induction with
  | zero => rw [edge,order.1,first,final_sum,h,sub_zero]
  | succ i _ => rw [edge,order.2,increase,add_sub_cancel_left]

theorem integral {c : Equiv.Perm (Fin (n+1))} (order : CycleOrder c)
    (y : V (Fin (n+1))) (i : Fin (n+1)) : pref (edge c y) i=y i-y (Fin.last n) := by
  induction i using Fin.induction with
  | zero => rw [first,edge,order.1]
  | succ i ih => rw [increase,ih,show edge c y i.succ= y i.succ-y i.castSucc by rw [edge,order.2]]; abel

def change (p : Equiv.Perm (Fin (n+1))) : V (Fin (n+1)) →ₗ[K] V (Fin (n+1)) where
  toFun v := edge p (pref v)
  map_add' u v := by
    have add (i) : pref (u+v) i=pref u i+pref v i := by
      unfold pref; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _;split <;> simp
    funext i
    simp only [edge,add,Pi.add_apply]
    abel
  map_smul' a u := by
    have scale (i) : pref (a • u) i=a • pref u i := by
      unfold pref; rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _;split <;> simp
    funext i
    simp only [edge,scale,Pi.smul_apply,RingHom.id_apply,smul_sub]

theorem exact {c p : Equiv.Perm (Fin (n+1))} (order : CycleOrder c)
    (cycle : full p) : cubic (change p) ↔ p=c := by
  constructor
  · refine full_test p c _ cycle (fun v h => ⟨pref v,primitive order v h⟩) ?_
    intro y
    funext i
    change pref (edge c y) i-pref (edge c y) (p i)=y i-y (p i)
    rw [integral order,integral order,sub_sub_sub_cancel_right]
  · rintro rfl v
    have e : change p (change p v)=change p v :=
      primitive order _ (balanced _ _)
    rw [e,e]

/-- The ordinary transitivity hypothesis implies the functional form
used in the algebraic proof. -/
theorem transitive {I : Type} (p : Equiv.Perm I)
    (orbit : ∀ i j, ∃ k : ℕ, p^[k] i=j) : full p := by
  intro x e i j
  obtain ⟨k,rfl⟩ := orbit i j
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (sub_eq_zero.mp (congrFun e _))

end
end KnotRoundTrip.Three
