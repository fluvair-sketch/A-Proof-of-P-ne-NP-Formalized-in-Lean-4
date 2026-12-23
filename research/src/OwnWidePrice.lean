import OwnPace
import OwnWideQual

/-! Integer growth comparisons for one fixed clock. The multiplicative
polynomial and exponent are fixed before selecting a length threshold. -/
namespace CoastlineQ.Own.Growth
open Complexity
open PNPBlueprint.ClockDescent.BinaryClock

def modest (T : ℕ → ℕ) := ∃ H, ∀ n≥H, T n ≤ 2^(n/128)

theorem beats (c : ℕ) (pos : 0<c) (K a : ℕ) :
    ∃ H, ∀ n≥H, K*(n+1)^a ≤ 2^(n/c) := by
  obtain ⟨H,large⟩ := log_poly_eventually_linear (2*(K*c^a)) a
  refine ⟨H*c,?_⟩
  intro n hn
  let m := 2^(n/c)
  have enough : H≤m := ((Nat.le_div_iff_mul_le pos).mpr hn).trans (Nat.lt_two_pow_self.le)
  have huge := large m enough
  have power : n/c < m.size := Nat.lt_size.mpr (le_refl m)
  have mul := (Nat.div_lt_iff_lt_mul pos).mp power
  have cap : n+1 ≤ c*(m.size+1) := by
    rw [Nat.mul_comm c,Nat.succ_mul]
    omega
  apply (Nat.mul_le_mul_left K (Nat.pow_le_pow_left cap a)).trans
  rw [mul_pow,←Nat.mul_assoc]
  rw [Nat.mul_assoc 2] at huge
  change _ ≤ m
  omega

variable {T : ℕ → ℕ} {a K c B : ℕ}

theorem poly (h : BigO T (·^a)) : modest T := by
  obtain ⟨k,n₀,initial⟩ := BigO.exists_nat_bound h
  obtain ⟨n₁,later⟩ := beats 128 (by decide) k a
  refine ⟨max n₀ n₁,fun n l => ?_⟩
  obtain ⟨u,v⟩ := max_le_iff.mp l
  exact (initial n u).trans ((Nat.mul_le_mul_left k
    (Nat.pow_le_pow_left (Nat.le_succ n) a)).trans (later n v))

theorem expand (pos : 0<K) (rate : 256*K≤c)
    (h : ∀ n, T n≤B*(n+2)^K*2^(K*(n/c))) : modest T := by
  obtain ⟨H,cheap⟩ := beats 256 (by decide) (B*2^K) K
  refine ⟨H,?_⟩
  intro n hn
  have part : B*(n+2)^K ≤ 2^(n/256) := by
    apply (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega : n+2 ≤ 2*(n+1)) K)).trans
    rw [mul_pow,←Nat.mul_assoc]
    exact cheap n hn
  have unit : n/c*c ≤ n := (Nat.le_div_iff_mul_le (by omega : 0<c)).mp le_rfl
  have exponent : K*(n/c) ≤ n/256 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<256)).mpr
    rw [show K*(n/c)*256 = n/c*(256*K) by ring]
    exact (Nat.mul_le_mul_left _ rate).trans unit
  apply (h n).trans
  apply (Nat.mul_le_mul part (Nat.pow_le_pow_right (by decide : 0<2) exponent)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Each of the two copies of the source clock contributes its own
exponent. The extra bits are bounded by the size of a linear factor. -/
theorem stamp_bound (j n b t : ℕ) (small : b≤n) (h : t≤2^(n/128)) :
    (Finish.duration j n b t).size ≤ (2*n+9*j+27).size + 2*(n/128) := by
  let M := 2^(n/128)
  have pos : 0<M := Nat.two_pow_pos _
  have square : M ≤ M^2 := Nat.le_self_pow (by decide) M
  have first : b+n+3*j+15 ≤ (b+n+3*j+15)*M^2 :=
    Nat.le_mul_of_pos_right _ (by omega)
  have second := Nat.mul_le_mul_left (6*(j+1)) (Nat.pow_le_pow_left (show t≤M from h) 2)
  have last := Nat.mul_le_mul_left 6 ((show t≤M from h).trans square)
  have bill : Finish.duration j n b t ≤ (2*n+9*j+27)*M^2 := by
    apply le_trans _ (Nat.mul_le_mul_right (M^2)
      (show b+n+3*j+15+6*(j+1)+6 ≤ 2*n+9*j+27 by omega))
    rw [Nat.add_mul (b+n+3*j+15+6*(j+1)),Nat.add_mul (b+n+3*j+15)]
    exact Nat.add_le_add (Nat.add_le_add first second) last
  apply Nat.size_le.mpr
  rw [pow_add,Nat.mul_comm 2 (n/128),pow_mul]
  exact bill.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity))

theorem stamp (j : ℕ) (h : modest T) :
    ∃ H, ∀ n≥H, ∀ b≤n, (Finish.duration j n b (T n)).size ≤ n/16 := by
  obtain ⟨A,bound⟩ := h
  obtain ⟨B,room⟩ := beats 128 (by decide) (9*j+28) 1
  refine ⟨max A B,?_⟩
  intro n l b small
  obtain ⟨early,late⟩ := max_le_iff.mp l
  have enough := room n late
  rw [pow_one] at enough
  have size : (2*n+9*j+27).size ≤ n/128 :=
    Nat.size_le.mpr ((show 2*n+9*j+27 < (9*j+28)*(n+1) by nlinarith).trans_le enough)
  exact (stamp_bound j n b (T n) small (bound n early)).trans (by omega)

end CoastlineQ.Own.Growth
#print axioms CoastlineQ.Own.Growth.beats
#print axioms CoastlineQ.Own.Growth.poly
#print axioms CoastlineQ.Own.Growth.expand
#print axioms CoastlineQ.Own.Growth.stamp
