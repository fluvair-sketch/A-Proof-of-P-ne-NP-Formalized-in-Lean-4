import TraceSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact residual of an arbitrary signal, on the actual fibers of a joint
observation. All inner products are normalized by the size of the cube. -/
namespace FiberEnergy
open GateSelf WalshCube TraceSum
open scoped Classical
noncomputable section
variable {r : ℕ} {Y : Type}

def volume (r : ℕ) : ℚ := Fintype.card (Vec r)

theorem volpos (r : ℕ) : 0 < volume r := by
  unfold volume
  exact_mod_cast Fintype.card_pos

def average (W : Vec r → Y) (f : Vec r → ℚ) (y : Y) :=
  (∑ v ∈ fiber W y, f v) / ((fiber W y).card : ℚ)

def projected (W : Vec r → Y) (f : Vec r → ℚ) : ℚ :=
  (∑ y ∈ classes W, (∑ v ∈ fiber W y, f v)^2 / ((fiber W y).card : ℚ)) / volume r

def residual (W : Vec r → Y) (f : Vec r → ℚ) : ℚ :=
  (∑ v, (f v - average W f (W v))^2) / volume r

def ConstantOn (W : Vec r → Y) (f : Vec r → ℚ) :=
  ∀ v w, W v = W w → f v = f w

theorem residual_nonneg (W : Vec r → Y) (f : Vec r → ℚ) : 0 ≤ residual W f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (volpos _).le

private theorem variance (W : Vec r → Y) (f : Vec r → ℚ) (y : Y) (hy : y ∈ classes W) :
    (∑ v ∈ fiber W y, (f v - average W f (W v))^2) =
    (∑ v ∈ fiber W y, (f v)^2) - (∑ v ∈ fiber W y, f v)^2 / ((fiber W y).card : ℚ) := by
  have nz : ((fiber W y).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (occupied W hy)).ne'
  let a := average W f y
  calc
    _ = ∑ v ∈ fiber W y, ((f v)^2 - (2*a) * f v + a^2) := by
      apply Finset.sum_congr rfl
      intro v hv
      have e : W v = y := (Finset.mem_filter.mp hv).2
      rw [e];change (f v - a)^2 = _;ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      unfold a average
      field_simp
      ring

theorem pythagoras (W : Vec r → Y) (f : Vec r → ℚ) :
    residual W f = (∑ v, (f v)^2) / volume r - projected W f := by
  unfold residual projected
  rw [← sub_div,← by_fiber W (fun v => (f v - average W f (W v))^2),
    ← by_fiber W (fun v => (f v)^2),← Finset.sum_sub_distrib]
  exact congrArg (fun z : ℚ => z / volume r) (Finset.sum_congr rfl (variance W f))

theorem exact_zero (W : Vec r → Y) (f : Vec r → ℚ) :
    residual W f = 0 ↔ ConstantOn W f := by
  have vol := volpos r
  unfold residual
  rw [div_eq_zero_iff, or_iff_left vol.ne']
  constructor
  · intro hz
    have balance (v : Vec r) : f v = average W f (W v) := by
      have e := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg (f i - average W f (W i)))).mp hz v (Finset.mem_univ v)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    intro v w h
    exact (balance v).trans ((congrArg (average W f) h).trans (balance w).symm)
  · intro const
    apply Finset.sum_eq_zero
    intro v _
    have mem : v ∈ fiber W (W v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have nz : ((fiber W (W v)).card : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨v,mem⟩).ne'
    have eq : average W f (W v) = f v := by
      unfold average
      rw [div_eq_iff nz]
      have onFiber : (∑ u ∈ fiber W (W v), f u) = ∑ _ ∈ fiber W (W v), f v :=
        Finset.sum_congr rfl (fun u hu => const u v ((Finset.mem_filter.mp hu).2))
      rw [onFiber,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rw [eq,sub_self,zero_pow (by decide : 2 ≠ 0)]

theorem detects (W : Vec r → Y) (f : Vec r → ℚ) :
    0 < residual W f ↔ ∃ v w, W v = W w ∧ f v ≠ f w := by
  rw [lt_iff_le_and_ne, and_iff_right (residual_nonneg W f),ne_comm,ne_eq,exact_zero]
  constructor
  · intro h
    by_contra no
    exact h (fun v w he => Classical.byContradiction fun ne => no ⟨v,w,he,ne⟩)
  · rintro ⟨v,w,eq,diff⟩ c
    exact diff (c v w eq)

theorem character (W : Vec r → Y) (u : Vec r) :
    residual W (chi u) = 1 - energy W u := by
  have hz := (volpos r).ne'
  rw [pythagoras]
  have norm : (∑ v, (chi u v)^2) = volume r := by
    simp only [sq,chi_mul_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,volume]
  rw [norm,div_self hz]; rfl

theorem unit_iff (W : Vec r → Y) (u : Vec r) : energy W u = 1 ↔ ConstantOn W (chi u) := by
  rw [← exact_zero,character,sub_eq_zero,eq_comm]

theorem less_iff (W : Vec r → Y) (u : Vec r) :
    energy W u < 1 ↔ ∃ v w, W v = W w ∧ chi u v ≠ chi u w := by
  rw [← detects,character,sub_pos]
end
end FiberEnergy
