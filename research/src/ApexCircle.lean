import ApexGauge

/-! Winding one obstructs contraction of the explicit circle.
The proof uses a lifted logarithm and a homotopy with a moving
base point. -/
namespace KnotRoundTrip.Next.Shore.Apex
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {m s t h x y l : Bool} {a : TotalAssignment}

open unitInterval
open scoped ContinuousMap

open Spot.Ordered.Screen (advance angular)
open scoped Real

def phase (t : I) : ℂ := (t.val:ℂ)*angular 2
theorem phase_c : Continuous phase := by unfold phase;fun_prop
def path (t : I) : Ring :=
  ⟨Complex.exp (phase t),by
    rw [Complex.norm_exp]
    simp [phase,angular,Complex.mul_re]⟩

theorem path_c : Continuous path :=
  (Complex.continuous_exp.comp phase_c).subtype_mk _
theorem lap : path 0=path 1 := by
  apply Subtype.ext
  have v : Complex.exp (angular 2)=1 := by
    rw [show angular 2=2*Real.pi*Complex.I by unfold angular;push_cast;ring]
    exact Complex.exp_two_pi_mul_I
  simp [path,phase,v]
theorem turn : advance (fun t => (path t).val) (angular 2) :=
  ⟨phase,phase_c,fun _ => rfl,by simp [phase]⟩

theorem essential : ¬ContractibleSpace Ring := by
  intro h
  obtain ⟨a,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp h
  let L : I×I → ℂ := fun r => (H (r.1,path r.2)).val
  have m : Continuous L := continuous_subtype_val.comp
    (H.continuous.comp (continuous_fst.prodMk (path_c.comp continuous_snd)))
  refine Overall.Cap.free_base L m (fun r => circle_ne (H _)) ?_ ?_ ?_
  · intro t
    change (H (t,path 0)).val=(H (t,path 1)).val
    rw [lap]
  · have e : (fun t => L (0,t))=(fun t => (path t).val) := by
      funext t;exact congrArg Subtype.val (H.map_zero_left (path t))
    rw [e];exact turn
  intro t
  have k (i : I) : L (1,i)=a.val := congrArg Subtype.val (H.map_one_left (path i))
  exact (k _).trans (k _).symm

end
end KnotRoundTrip.Next.Shore.Apex
