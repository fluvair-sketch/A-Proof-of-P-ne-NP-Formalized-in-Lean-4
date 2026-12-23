import VLResiduePivot
import VLWindow

/-! The small real error is controlled solely by a determinant window.
No entry of this error needs to vanish. Together with dyadic image
sizes, the strict factor two in the window loses no bit of volume. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open LinearMap
variable {I : Type} [Fintype I] [LinearOrder I] {q h : ℕ}

omit [LinearOrder I] in
theorem all_periods {A : Matrix I I ℝ} (c : Clear h A) (q : ℕ) (x : Z I) :
    send q A ((2^(q+h):ℕ) • x)=0 := by
  obtain ⟨z,hz⟩ := clear c x
  change proj I q (act A _)=0
  rw [map_nsmul,mod0]
  exact ⟨z,by rw [hz,pow_add,mul_smul]⟩

theorem integer_det (A : Matrix I I ℝ) (W : Matrix I I ℤ)
    (ker : ∀ j, send q A (W.col j)=0) :
    ∃ z : ℤ, A.det*(W.det:ℝ)=(2:ℝ)^(q*Fintype.card I)*(z:ℝ) := by
  choose c hc using fun j => mod0.mp (show proj I q (act A (W.col j))=0 from ker j)
  let V : Matrix I I ℤ := Matrix.of fun i j => c j i
  have eq : A * W.map (fun x => (x:ℝ)) = (2:ℝ)^q • V.map (fun x => (x:ℝ)) := by
    ext i j
    have v := congrFun (hc j) i
    change (2^q:ℕ) • ((c j i):ℝ) = act A (W.col j) i at v
    rw [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at v
    exact v.symm
  refine ⟨V.det,?_⟩
  have d := congrArg Matrix.det eq
  rwa [Matrix.det_mul,← Int.cast_det,Matrix.det_smul,← Int.cast_det,← pow_mul] at d

private theorem estimate {s t : ℕ} {w z : ℤ} {x : ℝ} (pos : 0<x) (small : x<2)
    (step : 0<w) (bound : w.natAbs ≤ 2^s)
    (eq : x*(w:ℝ)=(2:ℝ)^t*(z:ℝ)) : (2:ℕ)^t ≤ 2^s := by
  have wp : 0 < (w:ℝ) := by exact_mod_cast step
  have zp : 0 < (z:ℝ) := pos_of_mul_pos_right (eq ▸ (mul_pos pos wp)) (by positivity)
  have zi : 1 ≤ z := by
    have z' : (0:ℤ)<z := by exact_mod_cast zp
    omega
  have zr : (1:ℝ) ≤ z := by exact_mod_cast zi
  have b : (w:ℝ) ≤ 2^s := by
    have wi : w ≤ ((2^s:ℕ):ℤ) := by omega
    exact_mod_cast wi
  by_contra! gt
  have lt : s<t := lt_of_not_ge (fun le => not_lt_of_ge (Nat.pow_le_pow_right (by decide) le) gt)
  have e : (2:ℝ)^t < 2^(s+1) := by
    calc
      _ ≤ (2:ℝ)^t*(z:ℝ) := le_mul_of_one_le_right (by positivity) zr
      _ = x*(w:ℝ) := eq.symm
      _ < 2*(w:ℝ) := mul_lt_mul_of_pos_right small wp
      _ ≤ 2*2^s := mul_le_mul_of_nonneg_left b (by norm_num)
      _ = _ := (pow_succ' _ _).symm
  exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) lt)) e

theorem abs_lower {A : Matrix I I ℝ} (c : Clear h A) (q : ℕ)
    (pos : 0 < |A.det|) (small : |A.det| < 2) :
    2^(q*Fintype.card I) ≤ Nat.card (image q A) := by
  let _ : Finite (range (send q A)) := (bound c q).1
  obtain ⟨W,k,p,s⟩ := box (send q A) (m:=2^(q+h)) (by positivity) (all_periods c q)
  obtain ⟨z,e⟩ := integer_det _ W k
  obtain ⟨a,_,pow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (cardinal_dvd c q)
  change W.det.natAbs ≤ Nat.card (image q A) at s
  rw [pow] at s ⊢
  have d := congrArg (fun r : ℝ => |r|) e
  have wp : (0:ℝ)<W.det := by exact_mod_cast p
  change |A.det*(W.det:ℝ)| = |(2:ℝ)^(q*Fintype.card I)*(z:ℝ)| at d
  rw [abs_mul,abs_of_pos wp,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(q*Fintype.card I)),
    ← Int.cast_abs] at d
  exact estimate pos small p s d

end
end VerifierLift.Residue
