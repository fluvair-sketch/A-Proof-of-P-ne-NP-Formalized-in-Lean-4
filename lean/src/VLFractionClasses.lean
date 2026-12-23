import VLFractionPay

/-!
Start with an integral kernel of codimension at most b. A single
additional admissible vector whose measured component is Q/2^s
supplies 2^s distinct cosets of that kernel, including zero.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open LinearMap PNP Replay Residue
variable {E q s : ℕ} {J : Type} [Fintype J]

private theorem cancel_step (le : s≤q) {a b : Fin (2^s)} {z : ℤ}
    (e : (2:ℝ)^q*z=((a.val:ℝ)-b.val)*2^(q-s)) : a=b := by
  have eq : (2:ℝ)^s*z=(a.val:ℝ)-b.val := by
    apply mul_right_cancel₀ (show (2:ℝ)^(q-s)≠0 by positivity)
    rw [← e,mul_right_comm,← pow_add,Nat.add_sub_of_le le]
  have l : (a.val:ℝ)<(2:ℝ)^s := by exact_mod_cast a.isLt
  have r : (b.val:ℝ)<(2:ℝ)^s := by exact_mod_cast b.isLt
  rcases lt_trichotomy z 0 with n|n|n
  · have h : (z:ℝ)≤ -1 := by exact_mod_cast (show z≤ -1 by omega)
    have bnd := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2^s)
    linarith only [bnd,r,eq,Nat.cast_nonneg (α:=ℝ) a.val]
  · rw [n,Int.cast_zero,mul_zero,eq_comm,sub_eq_zero] at eq
    exact Fin.ext (Nat.cast_injective (R:=ℝ) eq)
  · have h : (1:ℝ)≤z := by exact_mod_cast (show 1≤z by omega)
    have bnd := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2^s)
    linarith only [bnd,l,eq,Nat.cast_nonneg (α:=ℝ) b.val]

omit [Fintype J] in
theorem distinct_steps (le : s≤q) (x : Residue.R J) (i : J) (at' : x i=(2:ℝ)^(q-s)) :
    Function.Injective (fun a : Fin (2^s) => a.val • proj J q x) := by
  intro a b same
  change a.val • proj J q x=b.val • proj J q x at same
  have z : proj J q (a.val • x-b.val • x)=0 := by
    rw [map_sub,map_nsmul,map_nsmul,same,sub_self]
  obtain ⟨u,e⟩ := mod0.mp z
  have h := congrFun e i
  change (2^q:ℕ) • (u i:ℝ)=a.val • x i-b.val • x i at h
  simp only [at',nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  exact cancel_step (z:=u i) le (by rw [sub_mul];exact h)

theorem extra {M : Matrix J (Slot E) ℝ} (c : Clear 0 M)
    (small : Fintype.card J≤2^E) (le : s≤q)
    (U : Submodule ℤ (Space (Slot E) q)) (sub : U ≤ integers (Slot E) q)
    (base : ∀ x, act M x=0 → reduce (Slot E) q x∈U) (z : Z (Slot E))
    (present : reduce (Slot E) q z∈U) (i : J) (unit : act M z i=(2:ℝ)^(q-s)) :
    2^(q*(2^E-Fintype.card J)+s) ≤ Nat.card U := by
  let f := descend q c
  let K := (ker (act M)).map (reduce (Slot E) q)
  let _ := finite_integers (Slot E) q
  let _ := finite_integers J q
  let _ := finite_of sub
  let _ : Finite ↥(U⊓ker f) := finite_of inf_le_left
  have inGroup : U.map f ≤ integers J q := by
    have le' : (integers (Slot E) q).map f ≤ integers J q := by
      unfold f;rw [image_eq];exact in_group c
    exact (Submodule.map_mono sub).trans le'
  let _ := finite_of inGroup
  have ins : K≤U⊓ker f := by
    rintro _ ⟨x,h,rfl⟩
    refine ⟨base x h,?_⟩
    change proj J q (act M x)=0
    rw [mem_ker.mp h,map_zero]
  have lower : 2^(q*(2^E-Fintype.card J))≤Nat.card K := by
    have a := kernel_size c (q:=q)
    rw [Fintype.card_fin] at a
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2:ℕ)^(q*Fintype.card J) by positivity)
    rw [← pow_add,← Nat.mul_add,Nat.add_sub_of_le small]
    exact a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Matrix.rank_le_card_height M))))
  have good : proj J q (act M z)∈U.map f :=
    ⟨_,present,rfl⟩
  let g : Fin (2^s) → ↥(U.map f) := fun a =>
    ⟨_,(U.map f).nsmul_mem good a.val⟩
  have gi : Function.Injective g := fun _ _ e =>
    distinct_steps le _ i unit (congrArg Subtype.val e)
  have hi := Nat.card_le_card_of_injective g gi
  rw [Nat.card_fin] at hi
  rw [pow_add,← restrict f U]
  exact Nat.mul_le_mul (lower.trans (mono ins)) hi

end
end VerifierLift.Fraction
