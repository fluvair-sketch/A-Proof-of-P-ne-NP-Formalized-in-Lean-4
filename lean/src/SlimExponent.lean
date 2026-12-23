import SlimTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Convert the integer margin into the standard real-power notation.
No claim about the endpoint exponent 3/2 is made. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}
variable {M : TM 1} {z y : Bits}

open Filter Asymptotics
variable {T : ℕ → ℕ} {α : ℝ}

def Time (T : ℕ → ℕ) (α : ℝ) :=
  (fun n : ℕ => (T n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α)

theorem gap (p : α<3/2) : ∃ r : ℕ, 0<r ∧ 1+(max 1 α)*(2*r:ℕ)≤(3*r:ℕ) := by
  let a := max 1 α
  have v : a<3/2 := max_lt (by norm_num) p
  have h : 0<3-2*a := by linarith
  obtain ⟨r,s⟩ := exists_nat_gt (1/(3-2*a))
  have t : 0<(r:ℝ) := lt_trans (by positivity) s
  refine ⟨r,by exact_mod_cast t,?_⟩
  have e := (div_lt_iff₀ h).mp s
  change 1+a*((↑(2*r:ℕ)):ℝ)≤(↑(3*r:ℕ):ℝ)
  push_cast;linarith

theorem integer_bound (p : α<3/2) (q : Time T α) : small T := by
  obtain ⟨r,b,t⟩ := gap p
  rw [Time,Asymptotics.isBigO_iff] at q
  obtain ⟨c,h⟩ := q
  obtain ⟨u,v⟩ := Filter.eventually_atTop.1 h
  let C := ⌈c⌉₊
  let a := max 1 α
  refine ⟨(C+4)^(2*r),0,r,u+1,b,fun n k => ?_⟩
  have hn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have pos : 0≤(n:ℝ) := by positivity
  have z := v n (by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (T n) : (0:ℝ)≤T n),abs_of_nonneg (Real.rpow_nonneg pos _)] at z
  have m : (T n : ℝ)≤C*(n:ℝ)^a := z.trans ((mul_le_mul_of_nonneg_right
    (Nat.le_ceil c) (Real.rpow_nonneg pos α)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (le_max_right (1:ℝ) α))
      (Nat.cast_nonneg _)))
  have lt : (n:ℝ)≤(n:ℝ)^a := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (le_max_left (1:ℝ) α)
  have e : (scale n (T n):ℝ)≤((C:ℝ)+4)*(n:ℝ)^a := by
    unfold scale
    push_cast;linarith
  have y : (n:ℝ)*(scale n (T n):ℝ)^(2*r) ≤ ((C:ℝ)+4)^(2*r)*(n:ℝ)^(3*r) := by
    calc
      _ ≤ (n:ℝ)*(((C:ℝ)+4)*(n:ℝ)^a)^(2*r) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e _) pos
      _ = ((C:ℝ)+4)^(2*r)*((n:ℝ)^(1+a*(2*r:ℕ))) := by
        rw [Real.rpow_add (by linarith : (0:ℝ)<n),Real.rpow_one,
          Real.rpow_mul_natCast pos a,mul_pow];ring
      _ ≤ _ := by
        rw [←Real.rpow_natCast (n:ℝ) (3*r)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn t) (by positivity)
  rw [Nat.pow_zero,Nat.mul_one]
  exact_mod_cast y

theorem lower_real (M : TM 1) (d : decides M T) (p : α<3/2) :
    ¬Time T α := fun v => impossible M d (integer_bound p v)
theorem transferred (s : logSimulation T) (p : α<3/2) :
    ¬Time T α := fun v => standard s (integer_bound p v)

end
end KnotRoundTrip.Next.Shore.Slim
