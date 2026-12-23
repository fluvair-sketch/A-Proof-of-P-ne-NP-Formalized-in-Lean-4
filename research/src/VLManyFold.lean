import VLManySwaps

/-!
One integral linear combination of slices is applied to all summands
and to both aggregate errors. A single bad entry per active label
suffices. The ℓ¹ coefficient bound is independent of the query count.
-/
namespace VerifierLift.Many
noncomputable section
open scoped Classical
open Pencil (Tri a b c)
variable {I U J : Type} {S : Finset I} {r : ℕ}

def collect (s : Finset I) (w : ↥s → U) : Tensor J (Address I U) →+ Tensor J Tri where
  toFun T := fun z =>
    match z with
    | .inl i => T (.inl i)
    | .inr _ => T (.inl false)+ ∑ i : ↥s, (T (.inr (i.val,w i))-T (.inl false))
  map_zero' := by funext z;cases z <;> simp
  map_add' T Y := by
    funext z
    cases z with
    | inl _ => rfl
    | inr _ =>
      simp only [Pi.add_apply,add_sub_add_comm,Finset.sum_add_distrib]
      abel

def coeff (s : Finset I) (w : ↥s → U) (z : Address I U → ℝ) : Tri → ℝ
  | .inl i => z (.inl i)
  | .inr _ => z (.inl false)+ ∑ i : ↥s, (z (.inr (i.val,w i))-z (.inl false))

theorem coordinate (s : Finset I) (w : ↥s → U) (T : Tensor J (Address I U)) (i j : J) :
    collect s w T c i j=T (.inl false) i j+
      ∑ k : ↥s, (T (.inr (k.val,w k)) i j-T (.inl false) i j) := by
  change (T (.inl false)+ ∑ k : ↥s, (T (.inr (k.val,w k))-T (.inl false))) i j=_
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.sub_apply]

theorem pure (s : Finset I) (w : ↥s → U) (x y : J → ℝ) (z : Address I U → ℝ) :
    collect s w (pureT x y z)=pureT x y (coeff s w z) := by
  funext t
  rcases t with t|⟨⟩
  · rfl
  · ext i j
    change collect s w (pureT x y z) c i j=pureT x y (coeff s w z) c i j
    rw [coordinate]
    simp only [c,pureT,coeff,Matrix.of_apply,mul_add,Finset.mul_sum,mul_sub]

theorem natural (w : ↥S → U) {T : Tensor J (Address I U)} (h : Width T r) :
    Width (collect S w T) r := by
  obtain ⟨x,y,z,rfl⟩ := h
  rw [map_sum]
  simp_rw [pure]
  exact ⟨x,y,fun i => coeff S w (z i),rfl⟩

theorem sumgrid {A : Type} (s : Finset A) {x y : ℝ} (f : A → ℝ)
    (h : ∀ a, Grid x y (f a)) : Grid x y (∑ a∈s, f a) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact grid_zero _ _
  | insert a s not ih => rw [Finset.sum_insert not];exact (h a).add ih

theorem grid (w : ↥S → U) {T : Tensor J (Address I U)} {x y : ℝ} (h : OnGrid x y T) :
    OnGrid x y (collect S w T) := by
  rintro (u|⟨⟩) i j
  · exact h _ _ _
  · change Grid x y (collect S w T c i j)
    rw [coordinate]
    exact (h _ _ _).add (sumgrid _ _ fun _ => (h _ _ _).sub (h _ _ _))

def boost (I : Type) [Fintype I] := 1+2*Fintype.card I

theorem noise [Fintype I] (w : ↥S → U) {T : Tensor J (Address I U)} {e : ℝ}
    (pos : 0≤e) (h : Tiny e T) : Tiny ((boost I:ℝ)*e) (collect S w T) := by
  have le : (S.card:ℝ)≤Fintype.card I := Nat.cast_le.mpr (Finset.card_le_univ S)
  have grow : e≤(boost I:ℝ)*e := by
    have q : 1≤(boost I:ℝ) := by simp [boost]
    exact le_mul_of_one_le_left pos q
  rintro (u|⟨⟩) i j
  · exact (h _ _ _).trans grow
  · change |collect S w T c i j|≤(boost I:ℝ)*e
    rw [coordinate]
    refine (abs_add_le _ _).trans ?_
    have p (k : ↥S) :
        |T (.inr (k.val,w k)) i j-T (.inl false) i j| ≤ e+e :=
      (abs_sub _ _).trans (add_le_add (h _ _ _) (h _ _ _))
    have est : |∑ k : ↥S, (T (.inr (k.val,w k)) i j-T (.inl false) i j)| ≤
        ∑ _k : ↥S, (e+e) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => p k)
    refine (add_le_add (h (.inl false) i j) est).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (add_nonneg pos pos))).trans_eq
      (by simp only [boost,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat];ring)

end
end VerifierLift.Many
