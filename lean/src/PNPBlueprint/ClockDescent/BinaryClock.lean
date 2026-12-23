import Mathlib.Data.Nat.Size
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Asymptotics
namespace PNPBlueprint.ClockDescent.BinaryClock

theorem size_power_le_quadruple (n : ℕ) : 2^(n.size+1) ≤ 4*(n+1) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hp : 0 < n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    have hb : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
    have he : n.size+1 = (n.size-1)+2 := by omega
    rw [he,pow_add]
    change 2 ^ (n.size - 1) * 4 ≤ 4 * (n+1)
    omega

theorem log_poly_eventually_linear (C k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n.size+1)^k ≤ n+1 := by
  have h : (fun m : ℕ => (4*C : ℝ) * (m : ℝ)^k) =o[atTop] fun m => (2 : ℝ)^m :=
    (isLittleO_pow_const_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul_left _
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (h.bound (c := 1) zero_lt_one)
  refine ⟨2^m₀,?_⟩
  intro n hn
  have hb : m₀ < n.size := Nat.lt_size.mpr hn
  have hf := hm₀ (n.size+1) (by omega)
  simp only [one_mul, Real.norm_eq_abs] at hf
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hf
  have hnat : 4*C * (n.size+1)^k ≤ 2^(n.size+1) := by exact_mod_cast hf
  have hh := hnat.trans (size_power_le_quadruple n)
  nlinarith

/-- Closure at one fixed quadratic native clock, regardless of the
fixed polynomial exponent in the genuine binary packet length. -/
theorem scan_plus_packet_eventually_quadratic (C k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      C * (n+1) * (n.size+1) + C * (n.size+1)^k ≤ (n+1)^2 := by
  obtain ⟨A,hA⟩ := log_poly_eventually_linear (2*C) 1
  obtain ⟨B,hB⟩ := log_poly_eventually_linear (2*C) k
  refine ⟨max A B,?_⟩
  intro n hn
  have ha := hA n ((Nat.le_max_left A B).trans hn)
  have hb := hB n ((Nat.le_max_right A B).trans hn)
  rw [pow_one] at ha
  have hscan := Nat.mul_le_mul_left (n+1) ha
  have hp : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide) (n+1)
  nlinarith

#print axioms log_poly_eventually_linear
#print axioms scan_plus_packet_eventually_quadratic
end PNPBlueprint.ClockDescent.BinaryClock
