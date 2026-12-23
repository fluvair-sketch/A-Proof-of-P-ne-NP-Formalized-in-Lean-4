import VLResidueRank
import Mathlib.GroupTheory.OrderOfElement

/-!
A strict drop of a single unit cannot be financed by losing fewer
than q bits of common agreement. This is stronger than rounding the
cardinality inequality at the first step.
-/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open PNP Replay LinearMap
variable {I : Type} [Fintype I] [LinearOrder I] {q h : ℕ}

theorem even_of_small {A : Matrix I I ℝ} (int : Clear 0 A)
    (small : Nat.card (image q A) < 2^q) : Determinant.Divisible 1 A := by
  obtain ⟨d,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (cardinal_dvd int q)
  have dlt : d<q := by
    rw [eq] at small
    exact lt_of_not_ge (fun le => not_lt_of_ge (Nat.pow_le_pow_right (by decide) le) small)
  have kill (v : image q A) : (2^(q-1):ℕ) • v.val=0 := by
    have e : Nat.card (image q A) • v.val=0 :=
      congrArg Subtype.val (card_nsmul_eq_zero' (x:=v))
    have dvd : Nat.card (image q A) ∣ 2^(q-1) := by
      rw [eq]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨m,hm⟩ := dvd
    rw [hm,mul_comm,mul_smul,e,smul_zero]
  intro i j
  let z : Z I := fun k => if k=j then 1 else 0
  have e := kill (⟨send q A z,z,rfl⟩ : image q A)
  change (2^(q-1):ℕ) • proj I q (act A z)=0 at e
  rw [← map_nsmul,mod0] at e
  obtain ⟨y,hy⟩ := e
  have c := congrFun hy i
  change (2^q:ℕ) • (y i:ℝ) = (2^(q-1):ℕ) • (act A z i) at c
  have one : act A z i=A i j := by simp [apply_act,z]
  rw [one,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at c
  refine ⟨y i,?_⟩
  apply mul_left_cancel₀ (show (2:ℝ)^(q-1)≠0 by positivity)
  rw [← c,← mul_assoc,← pow_add,Nat.sub_add_cancel (show 1≤q by omega)]

theorem common_even {A : Matrix I I ℝ} (int : Clear h A) (U : Submodule ℤ (Space I q))
    (good : U ≤ (ker (send q A)).map (reduce I q))
    (large : 2^(q*(Fintype.card I-1)) < Nat.card U) : Determinant.Divisible 1 A := by
  have shrink {d : ℕ} (dA : Clear d A) :
      Determinant.Divisible 1 ((2^d:ℕ) • A) := by
    let M := (2^d:ℕ) • A
    have c : Clear 0 M := by
      apply integral
      intro i j
      unfold M
      rw [Matrix.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact dA i j
    have z : U ≤ integers I q ⊓ ker (descend q c) := by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := good hu
      refine ⟨⟨x,rfl⟩,?_⟩
      change send q M x=0
      have m : act M x=(2^d:ℕ) • act A x := by
        funext i
        simp only [apply_act,M,Matrix.smul_apply,Pi.smul_apply]
        simp only [nsmul_eq_mul,Finset.mul_sum,mul_assoc]
      rw [send,LinearMap.comp_apply,m,map_nsmul]
      exact (congrArg ((2^d:ℕ) • ·) (show proj I q (act A x)=0 from hx)).trans (smul_zero _)
    let _ := finite_integers I q
    let _ : Finite ↥(integers I q ⊓ ker (descend q c)) := finite_of inf_le_left
    have hsize := restrict (descend q c) (integers I q)
    rw [image_eq,size] at hsize
    apply even_of_small (q:=q) c
    by_contra! many
    have forced := Nat.mul_lt_mul_of_lt_of_le' (large.trans_le (mono z)) many
      (by positivity : 0<(2:ℕ)^q)
    rw [hsize,← pow_add,← Nat.mul_succ] at forced
    exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (show Fintype.card I≤Fintype.card I-1+1 by omega))) forced
  induction h with
  | zero =>
    simpa only [pow_zero,one_smul] using shrink int
  | succ h ih =>
    apply ih
    have e := shrink int
    intro i j
    obtain ⟨z,eq⟩ := e i j
    rw [Matrix.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ',
      mul_assoc,pow_one] at eq
    exact ⟨z,mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) eq⟩

end
end VerifierLift.Residue
