import FourthFibre

/-! A closed loop of nonzero complex discriminants keeps its total angular change under a free homotopy. The chosen exponent is an integer parameter supplied by the proof, not inferred from an arithmetic bill. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Spot.Ordered.Screen (advance angular angular_inj adv_unique adv_const adv_fixed adv_scale)
open unitInterval
open scoped Real ContinuousMap
variable {d : ℤ}

def trace (d : ℤ) (t : I) := (Apex.path t).val^d
theorem advance_power (d : ℤ) :
    advance (trace d) (angular (2*d)) := by
  refine ⟨fun t => (d:ℂ)*Apex.phase t,continuous_const.mul Apex.phase_c,
    fun t => Complex.exp_int_mul _ _,?_⟩
  simp [Apex.phase,angular]
  <;> ring

theorem fixed_degree (H : I×I → ℂ) (c : Continuous H)
    (n : ∀ x, H x≠0) (l : ∀ t, H (t,0)=H (t,1))
    (s : ∀ t, H (0,t)=trace d t)
    (f : ∀ t, H (1,t)=H (1,0)) : d=0 := by
  let F : I×I → ℂ := fun p => (H (p.1,0))⁻¹*H p
  have k : Continuous F :=
    ((c.comp (continuous_fst.prodMk continuous_const)).inv₀ (fun _ => n _)).mul c
  have a (t : I) : F (t,0)=1 := inv_mul_cancel₀ (n _)
  have b (t : I) : F (t,1)=1 := by
    change (H (t,0))⁻¹*H (t,1)=_
    rw [←l];exact a _
  have u : advance (fun t => H (0,t)) (angular (2*d)) := by
    rw [funext s];exact advance_power _
  have x := adv_fixed F k (fun p => mul_ne_zero (inv_ne_zero (n _)) (n _))
    (fun t => (a t).trans (a _).symm) (fun t => (b t).trans (b _).symm)
    ((adv_scale (inv_ne_zero (n (0,0)))).mp u)
  have z : (fun t => F (1,t))=(fun _ => (1:ℂ)) := by
    funext t
    change (H (1,0))⁻¹*H (1,t)=_
    rw [f t];exact a 1
  rw [z] at x
  have r : advance (fun _ => (1:ℂ)) (angular 0) := by
    rw [show angular 0=0 from by simp [angular]];exact adv_const one_ne_zero
  have e := angular_inj (adv_unique x r)
  omega

def track (d : ℤ) (t : I) := Complex.exp ((t.val:ℂ)*angular d)
theorem separate (d : ℤ) (t : I) : track d t ≠ -track d t := by
  have h : track d t≠0 := Complex.exp_ne_zero _
  intro k
  apply h
  have g : (2:ℂ)*track d t=0 := by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp k
  exact (mul_eq_zero.mp g).resolve_left (by norm_num)
theorem square (d : ℤ) (t : I) : track d t^2=trace d t := by
  change Complex.exp _ ^ 2=Complex.exp (Apex.phase t)^d
  rw [pow_two,←Complex.exp_add,←Complex.exp_int_mul]
  congr 1
  unfold Apex.phase angular
  push_cast
  ring

theorem starts (d : ℤ) : track d 0=1 := by simp [track]
theorem ends (d : ℤ) : track d 1=(-1:ℂ)^d := by
  simp [track,angular,Complex.exp_int_mul,Complex.exp_pi_mul_I]
theorem two (d : ℤ) : track (2*d) 1=track (2*d) 0 := by
  rw [starts,ends,zpow_mul]
  simp
theorem odd (d : ℤ) : track (2*d+1) 1= -track (2*d+1) 0 := by
  rw [starts,ends,zpow_add₀ (by norm_num),zpow_mul]
  simp

end
end KnotRoundTrip.Next.Fourth
