import Overlap
import TransportCert

/-! # Cross a candidate family without selecting a common point for the entire fiber

The measures refer to outputs of legal encoders, not to a distribution of
solutions. Different probes of the same candidate must use its whole label.
-/
namespace WalshStep
open GateSelf WalshCube LivePairs LiveFork PNP Overlap
open scoped Classical
noncomputable section
variable {r : ℕ}

def coeff (p : Vec r → ℚ) (a : Vec r) := ∑ i, p i * chi a i

def Dist (p : Vec r → ℚ) := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def skew (p q : Vec r → ℚ) :=
  ∑ a ∈ Finset.univ.erase (0 : Vec r), coeff p a * coeff q a

theorem dot_sum (p q : Vec r → ℚ) :
    (∑ a, coeff p a * coeff q a) = (∑ i, p i * q i) * (Fintype.card (Vec r) : ℚ) := by
  unfold coeff
  simp_rw [Finset.sum_mul_sum]
  rw [← Finset.sum_comm_cycle,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have expand (j : Vec r) : (∑ a, p i * chi a i * (q j * chi a j)) =
      p i * q j * (if i=j then (Fintype.card (Vec r) : ℚ) else 0) := by
    rw [← orth,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
  rw [Finset.sum_eq_single i]
  · rw [expand,ite_eq_left rfl]
  · intro j _ ne
    rw [expand,ite_eq_right (Ne.symm ne),mul_zero]
  · simp

theorem identity {p q : Vec r → ℚ} (hp : Dist p) (hq : Dist q) :
    1 + skew p q = (∑ i, p i * q i) * (Fintype.card (Vec r) : ℚ) := by
  have constant (a : Vec r → ℚ) (h : Dist a) : coeff a 0 = 1 := by
    simp only [coeff,zero_char,mul_one,h.2]
  rw [skew,Finset.sum_erase_eq_sub (Finset.mem_univ _),dot_sum,constant p hp,constant q hq]
  ring

theorem common {p q : Vec r → ℚ} (hp : Dist p) (hq : Dist q) :
    -1 < skew p q ↔ ∃ v, 0 < p v ∧ 0 < q v := by
  have pos : 0 < (Fintype.card (Vec r) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have nn (i : Vec r) (_ : i ∈ Finset.univ) := mul_nonneg (hp.1 i) (hq.1 i)
  constructor
  · intro h
    by_contra no
    have zero : (∑ i, p i * q i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases (hp.1 i).eq_or_lt with e|a
      · rw [← e,zero_mul]
      · have e := le_antisymm (le_of_not_gt (fun b => no ⟨i,a,b⟩)) (hq.1 i)
        rw [e,mul_zero]
    have f := identity hp hq
    rw [zero,zero_mul] at f
    linarith
  · rintro ⟨v,a,b⟩
    have gt : 0 < ∑ i, p i * q i := Finset.sum_pos' nn ⟨v,Finset.mem_univ _,mul_pos a b⟩
    have f := mul_pos gt pos
    rw [← identity hp hq] at f
    linarith

def distance (p q : Vec r → ℚ) :=
  ∑ a ∈ Finset.univ.erase (0 : Vec r), (coeff p a - coeff q a)^2

theorem below_four {p q : Vec r → ℚ} (hp : Dist p) (hq : Dist q)
    (low : distance p q < 4) : -1 < skew p q := by
  by_contra h
  have disjoint (v : Vec r) : p v*q v = 0 := by
    rcases (hp.1 v).eq_or_lt with e|a
    · rw [← e,zero_mul]
    rcases (hq.1 v).eq_or_lt with e|b
    · rw [← e,mul_zero]
    exact (h ((common hp hq).mpr ⟨v,a,b⟩)).elim
  let z : Vec r → ℚ := fun v => p v - q v
  have c (a : Vec r) : coeff z a = coeff p a - coeff q a := by
    simp only [coeff,z,sub_mul,Finset.sum_sub_distrib]
  have zero : coeff z 0 = 0 := by
    simp only [coeff,z,zero_char,mul_one,Finset.sum_sub_distrib,hp.2,hq.2,sub_self]
  have eq : distance p q = (∑ v, z v * z v) * (Fintype.card (Vec r) : ℚ) := by
    rw [← dot_sum,distance]
    simp_rw [← c,pow_two]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),zero,zero_mul,sub_zero]
  let m : ℚ := Fintype.card (Vec r)
  have pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have lower : (4:ℚ) ≤ (∑ v, z v * z v) * m := by
    have sq (v : Vec r) (_ : v ∈ Finset.univ) :
        4*(p v+q v)*m - 4 ≤ (z v * z v) * m^2 := by
      dsimp [z]
      nlinarith only [sq_nonneg ((p v + q v)*m - 2),
        congrArg (fun x : ℚ => x*m^2) (disjoint v)]
    have sums := Finset.sum_le_sum sq
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,
      hp.2,hq.2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul] at sums
    change 4*(1+1)*m - m*4 ≤ _ at sums
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [sums]
  exact (not_le_of_gt low) (eq.symm ▸ lower)

/-- This is an exact spectral criterion for a local coupled step. `support`
certifies that an observation code is reached by some allowed candidate.
No truth of the source is used to pick a support element. -/
theorem certify {X Y Z : Type} {S : Set X} {W : X → Y} {R : X → Set Z}
    (p : X → Vec r → ℚ) (label : Vec r → Z)
    (ok : ∀ x ∈ S, Dist (p x)) (support : ∀ x ∈ S, ∀ i, 0 < p x i → label i ∈ R x)
    (gain : ∀ x ∈ S, ∀ y ∈ S, W x = W y → -1 < skew (p x) (p y)) : Boolean S W R := by
  apply (exchange _ _ _).mp
  intro x hx y hy e
  obtain ⟨i,l,h⟩ := (common (ok x hx) (ok y hy)).mp (gain x hx y hy e)
  exact ⟨label i,support x hx i l,support y hy i h⟩
end
end WalshStep
