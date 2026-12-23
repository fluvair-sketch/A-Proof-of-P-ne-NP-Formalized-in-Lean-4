import FourthRead

/-! Continuous avoidance with a positive clearance. The error is measured pointwise on the fixed boundary. If the error is strictly below one plus the clearance, interpolation preserves the boundary winding. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Collision
open Apex (Point)
open unitInterval
open scoped ContinuousMap ComplexConjugate
variable {S : Set Point} {r : ℤ} {b s : Bool} {ε δ : ℝ}

open Spot.Ordered.Screen (advance angular adv_fixed adv_scale)
open scoped Real
theorem end_degree (H : I×I → ℂ) (h : Continuous H)
    (no : ∀ v, H v≠0) (ends : ∀ t, H (t,0)=H (t,1))
    (a : ∀ u, H (0,u)=trace r u) :
    advance (fun u => H (1,u)) (angular (2*r)) := by
  let E : I×I → ℂ := fun v => (H (v.1,0))⁻¹*H v
  have c : Continuous E :=
    ((h.comp (continuous_fst.prodMk continuous_const)).inv₀ (fun v => no _)).mul h
  have l (t) : E (t,0)=1 := inv_mul_cancel₀ (no _)
  have p (t) : E (t,1)=1 := by
    change (H (t,0))⁻¹*H (t,1)=1
    rw [←ends];exact l t
  have v : advance (fun u => H (0,u)) (angular (2*r)) := by
    rw [funext a];exact advance_power _
  exact (adv_scale (inv_ne_zero (no (1,0)))).mpr
    (adv_fixed E c (fun _ => mul_ne_zero (inv_ne_zero (no _)) (no _))
      (fun t => (l t).trans (l _).symm) (fun t => (p t).trans (p _).symm)
      ((adv_scale (inv_ne_zero (no (0,0)))).mp v))
def move (t : I) (a b : ℂ) := (1-t.val) • a + t.val • b
theorem opposite {a b : ℂ} {t : I} (g : move t a b=0) :
    ‖b-a‖=‖a‖+‖b‖ := by
  have k : (1-t.val) • a= -(t.val • b) := eq_neg_of_add_eq_zero_left g
  have x : t.val • (b-a)= -a := by
    rw [smul_sub,←neg_eq_iff_eq_neg.mpr k,sub_smul,one_smul]
    abel
  have y : (1-t.val) • (b-a)=b := by
    rw [smul_sub,k,sub_neg_eq_add,←add_smul,sub_add_cancel,one_smul]
  have l := congrArg norm x
  have v := congrArg norm y
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.2.1,norm_neg] at l
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.2.2)] at v
  linarith
theorem unit (z : Apex.Ring) (r : ℤ) : ‖z.val^r‖=1 := by rw [norm_zpow,z.2,one_zpow]
theorem preserves (i : ∀ z, rim z∈S) (f : C(↥S,ℂ)) (d : 0<δ)
    (margin : ∀ p, δ≤‖f p‖)
    (close : ∀ z : Apex.Ring, ‖f ⟨rim z,i z⟩-z.val^r‖<1+δ) :
    r∈windings S := by
  let v (t : I) : ↥S := ⟨rim (Apex.path t),i _⟩
  let H (x : I×I) := move x.1 (trace r x.2) (f (v x.2))
  have p : Continuous v := (rim_c.comp Apex.path_c).subtype_mk _
  have c : Continuous (trace r) :=
    (continuous_subtype_val.comp Apex.path_c).zpow₀ r (fun t => .inl (Apex.circle_ne _))
  have n (t) : f t≠0 := norm_pos_iff.mp (d.trans_le (margin t))
  have m : Continuous H :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (c.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (f.continuous.comp (p.comp continuous_snd)))
  have never (u : I×I) : H u≠0 := by
    intro z
    have y : ‖f (v u.2)-trace r u.2‖=‖trace r u.2‖+‖f (v u.2)‖ := opposite z
    have k : ‖f (v u.2)-trace r u.2‖<1+δ := close (Apex.path u.2)
    rw [y,show ‖trace r u.2‖=1 from unit _ _] at k
    exact not_lt_of_ge (margin (v u.2)) (lt_of_add_lt_add_left k)
  have same (t : I) : H (t,0)=H (t,1) := by
    have a : v 0=v 1 := Subtype.ext (congrArg rim Apex.lap)
    have b : trace r 0=trace r 1 := by rw [trace,trace,Apex.lap]
    change move t (trace r 0) (f (v 0))=move t (trace r 1) (f (v 1))
    rw [a,b]
  have k := end_degree H m never same (r:=r) (fun t => by simp [H,move])
  have q : (fun t => H (1,t))=(fun t => f (v t)) := by funext t;simp [H,move]
  rw [q] at k
  exact ⟨i,f,n,k⟩
def fits (S : Set Point) (r : ℤ) (δ ε : ℝ) :=
  ∃ (i : ∀ z, rim z∈S) (f : C(↥S,ℂ)), (∀ p, δ≤‖f p‖) ∧
    ∀ z : Apex.Ring, ‖f ⟨rim z,i z⟩-z.val^r‖≤ε

end Collision

end
end KnotRoundTrip.Next.Fourth
