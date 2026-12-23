import VLResidueLattice
import Mathlib.LinearAlgebra.Dimension.Localization

/-! Each paid matrix contributes at most its own (q+h)*r bits.
The rank comparison uses integral lattice columns and base change;
it makes no assertion that the supplied real factors are integral. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open Module LinearMap
open PNP
variable {I J : Type} [Fintype I] [Fintype J] {q h : ℕ}

def Clear (h : ℕ) (A : Matrix J I ℝ) := ∀ i j, ∃ z : ℤ, (2:ℝ)^h * A i j=(z:ℝ)

theorem height_rank {A : Matrix J I ℝ} (integer : Clear h A) :
    finrank ℤ (range (act A)) ≤ A.rank := by
  let M := range (act A)
  let r := finrank ℤ M
  let b := Module.finBasis ℤ M
  let B : Fin r → R J := fun i => (b i).val
  have bl : LinearIndependent ℤ B := b.linearIndependent.map' M.subtype M.ker_subtype
  let mult : R J →ₗ[ℤ] R J := (2^h:ℕ) • LinearMap.id
  have k : ker mult=⊥ := by
    refine eq_bot_iff.mpr (fun z hz => ?_)
    rw [Submodule.mem_bot]
    funext i
    have e : (2^h:ℕ) • z i=0 := congrFun (mem_ker.mp hz) i
    rw [nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  have bs := bl.map' mult k
  have int (i : Fin r) : ∃ z : Z J, emb J z=mult (B i) := by
    obtain ⟨x,eq⟩ := (b i).property
    change ∃ z, emb J z=mult (b i).val
    rw [← eq]
    exact clear integer x
  choose z hz using int
  have li : LinearIndependent ℤ z := by
    apply LinearIndependent.of_comp (emb J)
    have e : emb J ∘ z = mult ∘ B := funext hz
    rwa [e]
  have re : LinearIndependent ℝ (emb J ∘ z) :=
    (linearIndependent_algebraMap_comp_iff (S:=ℝ) (v:=z)).mpr li
  have mem (i : Fin r) : (emb J ∘ z) i ∈ range A.mulVecLin := by
    obtain ⟨x,eq⟩ := (b i).property
    rw [Function.comp_apply,hz]
    change (2^h:ℕ) • (b i).val ∈ _
    rw [← eq]
    exact (range A.mulVecLin).nsmul_mem ⟨emb _ x,rfl⟩ _
  have cut : LinearIndependent ℝ (fun i : Fin r =>
      (⟨_,mem i⟩ : ↥(range A.mulVecLin))) := re.codRestrict _ mem
  have le := cut.fintype_card_le_finrank
  rw [Fintype.card_fin] at le
  exact le

omit [Fintype J] in
theorem cardinal_dvd {A : Matrix J I ℝ} (integer : Clear h A) (q : ℕ) :
    Nat.card (image q A) ∣ 2^((q+h)*finrank ℤ (range (act A))) := by
  let M := range (act A)
  let g := (proj J q).domRestrict M
  have e : range g=image q A := by
    rw [image,send,LinearMap.range_comp]
    exact LinearMap.range_domRestrict M (proj J q)
  rw [← e,pow_mul]
  apply period
  intro v
  change proj J q ((2^(q+h):ℕ) • v.val)=0
  obtain ⟨x,hx⟩ := v.property
  obtain ⟨z,hz⟩ := clear integer x
  rw [mod0,← hx]
  exact ⟨z,by rw [hz,pow_add,mul_smul]⟩

theorem bound {A : Matrix J I ℝ} (integer : Clear h A) (q : ℕ) :
    Finite (image q A) ∧ Nat.card (image q A) ≤ 2^((q+h)*A.rank) := by
  have d := cardinal_dvd integer q
  have p : 0<(2:ℕ)^((q+h)*finrank ℤ (range (act A))) := by positivity
  exact ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero p.ne' d),
    (Nat.le_of_dvd p d).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (height_rank integer)))⟩

theorem kernel_size {C : Matrix J I ℝ} (clear : Clear h C) (q : ℕ) :
    2^(q*Fintype.card I) ≤
      2^(q*C.rank) * Nat.card ((ker (act C)).map (reduce I q)) := by
  have add := (ker (act C)).finrank_quotient_add_finrank
  rw [(act C).quotKerEquivRange.finrank_eq,finrank_pi] at add
  have le := height_rank clear
  rw [saturated,← pow_add,← Nat.mul_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end
end VerifierLift.Residue
