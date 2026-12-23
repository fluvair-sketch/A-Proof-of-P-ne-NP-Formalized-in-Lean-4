import VLSignalClosure
import Mathlib.Data.Int.GCD

/-!
For an input with first coordinates (1,t+1), the relevant integer
is the first h where either the sum t+2 has no further factor 2
or multiplying the displacement coefficient d by 2^h kills it.
This definition also covers d=0 without using infinity.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
variable {q t d h : ℕ}

def Stop (q t d h : ℕ) :=
  (∃ a : ℕ, Odd a ∧ t+2=2^h*a) ∨ 2^q∣2^h*d

theorem exists_stop (q t d : ℕ) : ∃ h, Stop q t d h :=
  ⟨q,Or.inr (dvd_mul_right _ _)⟩

def depth (q t d : ℕ) := Nat.find (exists_stop q t d)

theorem stop (q t d : ℕ) : Stop q t d (depth q t d) := Nat.find_spec _

theorem before (l : h<depth q t d) : ¬Stop q t d h := Nat.find_min _ l

theorem le (q t d : ℕ) : depth q t d≤q :=
  Nat.find_min' (exists_stop q t d) (Or.inr (dvd_mul_right _ _))

theorem divides (a : h≤depth q t d) : 2^h ∣ t+2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨b,eq⟩ := ih (by omega)
    have ev : 2∣b := by
      by_contra no
      have odd : Odd b := ⟨b/2,by omega⟩
      exact before (show h<depth q t d from a) (Or.inl ⟨b,odd,eq⟩)
    rw [eq,pow_succ]
    exact Nat.mul_dvd_mul_left _ ev

theorem remains (a : 0<depth q t d) : ¬ 2^(q-depth q t d+1) ∣ d := by
  intro div
  let h := depth q t d
  have small := le q t d
  have b := Nat.mul_dvd_mul_left (2^(h-1)) div
  rw [← pow_add,show h-1+(q-depth q t d+1)=q by unfold h;omega] at b
  exact before (show h-1<depth q t d by unfold h;omega) (Or.inr b)

/-- A convenient criterion for evaluating the formula without
    expanding the minimum. -/
theorem value (s : Stop q t d h) (a : 2^h∣t+2)
    (b : ∀ j<h, ¬2^q∣2^j*d) : depth q t d=h := by
  have upper : depth q t d≤h := Nat.find_min' _ s
  apply upper.antisymm
  by_contra! small
  rcases stop q t d with ⟨u,odd,y⟩|yes
  · have l := (pow_dvd_pow 2 (show depth q t d+1≤h from small)).trans a
    rw [y,pow_succ,mul_dvd_mul_iff_left (by positivity : (2:ℕ)^depth q t d≠0)] at l
    obtain ⟨v,e⟩ := odd
    omega
  · exact b _ small yes

theorem modular_coeff (q d a : ℕ) (p : Odd a) :
    ∃ u v : ℤ, 1+(u:ℝ)*a=(d:ℝ)+(2:ℝ)^q*v := by
  have co : Nat.Coprime a (2^q) := (Nat.coprime_two_right.mpr p).pow_right _
  let u := a.gcdA (2^q)
  let v := a.gcdB (2^q)
  have h : (1:ℝ)=(a:ℝ)*u+2^q*v := by
    have eq := Nat.gcd_eq_gcd_ab a (2^q)
    rw [co.gcd_eq_one] at eq
    unfold u v
    exact_mod_cast eq
  refine ⟨((d:ℤ)-1)*u,-((d:ℤ)-1)*v,?_⟩
  push_cast
  have z := congrArg (fun x : ℝ => ((d:ℝ)-1)*x) h
  linarith only [z]

end
end VerifierLift.Duo
