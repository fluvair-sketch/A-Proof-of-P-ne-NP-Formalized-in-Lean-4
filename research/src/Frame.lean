import AcrossBoards
import OneProbe

/-! # One test across a whole family, with a strict allowance for leakage

The list of characters is fixed but every board may produce different
observation fibers. If its own character is readable on each board, the
sum of all projected energies dominates the input energy on every signal.
Unlike a common annihilator, the individual leakage terms need not vanish.
-/
namespace Frame
open GateSelf WalshCube TraceSum FiberEnergy JoinedMenu AcrossBoards
open LivePairs PNP PivotFiber LastSplit
open scoped Classical
noncomputable section
variable {r k : ℕ} {Y : Type}

def norm (z : Vec r → ℚ) := (∑ v, (z v)^2) / volume r

def coefficient (z : Vec r → ℚ) (a : Vec r) := (∑ v, z v * chi a v) / volume r

theorem parseval (z : Vec r → ℚ) : (∑ a, (coefficient z a)^2) = norm z := by
  have main : (∑ a, (∑ v, z v * chi a v)^2) = (∑ v, (z v)^2)*volume r := by
    simp_rw [pow_two, Finset.sum_mul_sum]
    rw [← Finset.sum_comm_cycle,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    have expand (w : Vec r) : (∑ a, z v * chi a v * (z w * chi a w)) =
        z v * z w * (if v=w then volume r else 0) := by
      rw [← show (∑ a, chi a v * chi a w) = (if v=w then volume r else 0) from orth v w,
        Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
    rw [Finset.sum_eq_single v]
    · rw [expand,ite_eq_left rfl]
    · intro w _ ne
      rw [expand,ite_eq_right (Ne.symm ne),mul_zero]
    · simp
  unfold coefficient norm
  simp_rw [div_pow]
  have pos := volpos r
  rw [← sum_div_rat,main]
  field_simp

private theorem local_bound (W : Vec r → Y) (z : Vec r → ℚ) (a : Vec r)
    (h : ConstantOn W (chi a)) (c : ℚ) (y : Y) (hy : y ∈ classes W) :
    (∑ v ∈ fiber W y, (2*c*(z v * chi a v)-c^2)) ≤
      (∑ v ∈ fiber W y, z v)^2 / ((fiber W y).card : ℚ) := by
  obtain ⟨v,hv⟩ := occupied W hy
  have pos : 0 < ((fiber W y).card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v,hv⟩)
  calc
    _ = ∑ u ∈ fiber W y, (2*c*(z u * chi a v)-c^2) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [h u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)]
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,
        le_div_iff₀ pos]
      have algebra (x n b : ℚ) (hb : b*b=1) : (2*c*(x*b)-n*c^2)*n ≤ x^2 := by
        nlinarith only [sq_nonneg (x*b-n*c),congrArg (fun j : ℚ => x^2*j) hb]
      exact algebra _ _ _ (chi_mul_self a v)

theorem component (W : Vec r → Y) (z : Vec r → ℚ) (a : Vec r)
    (h : ConstantOn W (chi a)) : (coefficient z a)^2 ≤ projected W z := by
  have upper := Finset.sum_le_sum (s:=classes W) (local_bound W z a h (coefficient z a))
  rw [by_fiber W (fun v => (2 * coefficient z a * (z v * chi a v) - (coefficient z a)^2)),
    Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at upper
  unfold projected
  rw [le_div_iff₀ (volpos r)]
  apply le_trans _ upper
  have e : (∑ v, z v * chi a v) = coefficient z a * volume r :=
    (div_eq_iff (volpos r).ne').mp (rfl : coefficient z a = coefficient z a)
  rw [e]
  change _ ≤ _ - volume r * _
  exact le_of_eq (by ring)

def budget (W : Vec r → Vec r → Y) (z : Vec r → ℚ) :=
  ∑ u, projected (W u) z

theorem floor (W : Vec r → Vec r → Y) (z : Vec r → ℚ)
    (h : ∀ a, a ≠ 0 → ConstantOn (W a) (chi a)) : norm z ≤ budget W z := by
  rw [← parseval]
  apply Finset.sum_le_sum
  intro a _
  apply component
  by_cases e : a = 0
  · subst a
    exact fun v w _ => (zero_char v).trans (zero_char w).symm
  · exact h a e

theorem forced (W : Vec r → Vec r → Y) (z : Vec r → ℚ)
    (h : budget W z < norm z) : ∃ a, a ≠ 0 ∧ energy (W a) a < 1 := by
  by_contra no
  apply (not_le_of_gt h)
  apply floor
  intro a ha v w e
  by_contra diff
  exact no ⟨a,ha,(less_iff _ _).mpr ⟨v,w,e,diff⟩⟩

theorem critical {s : List TriangleSimulation.Probe} {t : TriangleSimulation.Probe}
    (h : Last k s t) {q : Family r} (hq : Actual q) (z : Vec r → ℚ) :
    norm z ≤ budget (seen q (after k s t)) z :=
  floor _ _ (fun a ha => (unit_iff _ _).mp (protected_last h (hq a ha)))

theorem advance (a : Seed.State) {q : Family r} (hq : Actual q) (z : Vec r → ℚ)
    (low : budget (seen q (view (Seed.splitAt a))) z < norm z) :
    ∃ b : Seed.State, Seed.Beats a b := by
  obtain ⟨u,hu,e⟩ := forced _ z low
  exact full_advance a (hq u hu) e
end
end Frame
