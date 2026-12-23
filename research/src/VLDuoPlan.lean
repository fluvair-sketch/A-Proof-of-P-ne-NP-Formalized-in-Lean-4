import VLDuoLower

/-!
Two decompositions share the same scalar equations. In the first,
the spare vector is e₁ and the height is set by t+2. In the second
it is e₂ and the height is set by the order of the displacement.
No hypothesis concerns the truth of a search problem.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open PNP Replay Residue Fraction Matrix
open Signal (I w)
variable {q t d h : ℕ}

def integral (a : ℝ) := ∃ z : ℤ, a=(z:ℝ)
def denomin (h : ℕ) (a : ℝ) := integral (2^h*a)
def axis (o : Bool) : Vec 6 := if o then e 2 else e 1
def rho (o : Bool) : Vec 6 := if o then e 2 else e 0+e 1
def lambda (o : Bool) (h : ℕ) : ℝ := if o then 2^h else 0
def alpha (o : Bool) (d : ℕ) : ℝ := if o then d else 1
def atR (o : Bool) (t : ℕ) : ℝ := if o then 0 else (t:ℝ)+2

theorem axis0 (o : Bool) : height 0 (axis o) := by cases o <;> exact integer _
theorem rho0 (o : Bool) : height 0 (rho o) := by
  cases o
  · exact (integer _).add (integer _)
  · exact integer _

theorem rho_at (o : Bool) (t : ℕ) : rho o ⬝ᵥ emb I (point t)=atR o t := by
  cases o <;> simp [rho,atR,add_dotProduct,(Raw.eval _ _).1,point_at] <;> ring

theorem int_alpha (o : Bool) (d : ℕ) : integral (alpha o d) := by
  cases o
  · exact ⟨1,by simp [alpha]⟩
  · exact ⟨d,by simp [alpha]⟩

theorem int_lambda (o : Bool) (h : ℕ) : integral (lambda o h) := by
  cases o
  · exact ⟨0,by simp [lambda]⟩
  · exact ⟨(2:ℤ)^h,by simp [lambda]⟩

theorem times {a : ℝ} {x : Vec 6} (z : integral a) (g : height h x) :
    height h (a • x) := by obtain ⟨_,rfl⟩ := z;exact g.scale _

theorem frac {a : ℝ} {x : Vec 6} (z : denomin h a) (g : height 0 x) :
    height h (a • x) := by
  intro i
  obtain ⟨v,hv⟩ := g i
  rw [pow_zero,one_mul] at hv
  obtain ⟨u,hu⟩ := z
  exact ⟨u*v,by rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,hu,hv,Int.cast_mul]⟩

structure Plan (q t d h : ℕ) where
  mode : Bool
  beta : ℝ
  den : denomin h beta
  relation : alpha mode d+lambda mode h*beta=1
  shift : ∃ z : ℤ, alpha mode d+beta*atR mode t=(d:ℝ)+2^q*z
  multiple : mode=true → (2:ℕ)^q∣2^h*d

theorem build (q t d : ℕ) : Nonempty (Plan q t d (depth q t d)) := by
  let h := depth q t d
  rcases stop q t d with ⟨a,odd,case'⟩|case'
  · obtain ⟨u,v,e⟩ := modular_coeff q d a odd
    refine ⟨⟨false,(u:ℝ)*tiny h,⟨u,?_⟩,by simp [alpha,lambda],⟨v,?_⟩,
      fun n => nomatch n⟩⟩
    · change 2^h*((u:ℝ)*tiny h)=_
      rw [mul_comm (u:ℝ),← mul_assoc,cancel,one_mul]
    · have p : (t:ℝ)+2=2^h*(a:ℝ) := by unfold h;exact_mod_cast case'
      simp only [alpha,atR,Bool.false_eq_true,ite_false]
      rw [p,← mul_assoc,mul_assoc (u:ℝ),mul_comm (tiny h) _,cancel,mul_one,e]
  · refine ⟨⟨true,(1-(d:ℝ))*tiny h,⟨1-(d:ℤ),?_⟩,?_,⟨0,by simp [alpha,atR]⟩,
      fun _ => case'⟩⟩
    · change 2^h*((1-(d:ℝ))*tiny h)=_
      rw [mul_comm (1-(d:ℝ)),← mul_assoc,cancel,one_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast]
    · change (d:ℝ)+2^h*((1-(d:ℝ))*tiny h)=1
      rw [mul_comm (1-(d:ℝ)),← mul_assoc,cancel,one_mul];ring

end
end VerifierLift.Duo
