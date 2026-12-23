import VLFractionClasses
import VLFractionBase

/-!
Retention needs one common representative, not a separate lift
for each bill. The integer kernel supplies Q^(N-b) classes and one
vector supplies an additional 2^s cosets. Its two active coordinates
are Q/2^s and Q, so it need not be a least nonnegative residue.
-/
namespace VerifierLift.Fraction.Frame
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {R : Type} [DecidableEq R] [Fintype R] {E q s : ℕ}
  (F : Frame E R) {i j : R} {T : Finset R}

def form (T : Finset R) (i : R) : Matrix (↥T) (Slot E) ℝ :=
  Matrix.of fun a => if a.val=i then F.h i-F.l i else F.h a.val

theorem form_clear (T : Finset R) (i : R) : Clear 0 (F.form T i) := by
  intro a
  by_cases hit : a.val=i
  · simp only [form,Matrix.of_apply,hit,ite_true]
    exact (F.h0 i).sub (F.l0 i)
  · simp only [form,Matrix.of_apply,ite_eq_right hit]
    exact F.h0 _

theorem measure (T : Finset R) (i : R) (a : ↥T) (x : Z (Slot E)) :
    act (F.form T i) x a=if a.val=i then F.h i ⬝ᵥ emb _ x - F.l i ⬝ᵥ emb _ x
      else F.h a.val ⬝ᵥ emb _ x := by
  change (if a.val=i then F.h i-F.l i else F.h a.val) ⬝ᵥ emb _ x=_
  split
  · exact sub_dotProduct _ _ _
  · rfl

def meets (T : Finset R) (i j : R) (s : ℕ) (x : Vec E) (r : ℝ) :=
  F.h i ⬝ᵥ x=F.l i ⬝ᵥ x+r ∧ F.h j ⬝ᵥ x=(2:ℝ)^s*r ∧
    ∀ a∈T, a≠i → a≠j → F.h a ⬝ᵥ x=0

theorem selected (hi : i∈T) (hj : j∈T) (ne : j≠i)
    {x : Vec E} {r : ℝ} (good : F.meets T i j s x r) :
    F.total *ᵥ x=F.rest T *ᵥ x+(F.l i ⬝ᵥ x+r) • F.w i + ((2:ℝ)^s*r) • F.w j := by
  have v : j∈T.erase i := Finset.mem_erase.mpr ⟨ne,hj⟩
  rw [F.decompose T,add_mulVec,F.apply T,← Finset.add_sum_erase _ _ hi,
    Finset.sum_eq_single_of_mem j v,good.1,good.2.1,add_assoc]
  intro a b neq
  obtain ⟨m,k⟩ := Finset.mem_erase.mp b
  rw [good.2.2 a k m neq,zero_smul]

theorem core_case (hi : i∈T) (hj : j∈T) (ne : j≠i) (s : ℕ)
    {x : Z (Slot E)} (h : act (F.form T i) x=0) :
    F.meets T i j s (emb _ x) 0 := by
  have case' (a : R) (m : a∈T) (e : a≠i) : F.h a ⬝ᵥ emb _ x=0 := by
    have z := congrFun h ⟨a,m⟩
    rw [F.measure,ite_eq_right e] at z
    exact z
  have z := congrFun h ⟨i,hi⟩
  rw [F.measure,ite_eq_left rfl,Pi.zero_apply,sub_eq_zero] at z
  exact ⟨by rw [add_zero,z],by rw [mul_zero,case' j hj ne],fun a m e _ => case' a m e⟩

def more (i j : R) (q s : ℕ) :=
  (2:ℝ)^(q-s) • F.v i+(2:ℝ)^q • F.v j

theorem extra_case (ne : j≠i) (le : s≤q) :
    F.meets T i j s (F.more i j q s) ((2:ℝ)^(q-s)) ∧
    F.l i ⬝ᵥ F.more i j q s=0 := by
  have other (a : R) (_ : a∈T) (e : a≠i) (z : a≠j) : F.h a ⬝ᵥ F.more i j q s=0 := by
    simp [more,dotProduct_add,dotProduct_smul,F.hv,e,z]
  refine ⟨⟨?_,?_,other⟩,?_⟩ <;>
    simp [more,dotProduct_add,dotProduct_smul,F.hv,F.lv,ne,Ne.symm ne,← pow_add,
      Nat.add_sub_of_le le]

theorem retain (hi : i∈T) (hj : j∈T) (ne : j≠i) (le : s≤q) (u : Book E)
    (good : ∀ (x : Z (Slot E)) (r : ℝ), F.meets T i j s (emb _ x) r →
      ((2:ℝ)^s*r=0 ∨ (2:ℝ)^s*r=2^q) → reduce _ q x∈shared q u) :
    keeps u q T.card s := by
  have a : height 0 (F.more i j q s) := ((F.v0 _).power _).add ((F.v0 _).power _)
  obtain ⟨z,hz⟩ := a.int
  obtain ⟨h,m⟩ := F.extra_case (T:=T) ne le
  have pre : reduce _ q z∈shared q u := good z _ (hz.symm ▸ h) (Or.inr (by
    rw [← pow_add,Nat.add_sub_of_le le]))
  have val : act (F.form T i) z ⟨i,hi⟩=(2:ℝ)^(q-s) := by
    rw [F.measure,ite_eq_left rfl,hz,h.1,m];ring
  have small : Fintype.card ↥T≤2^E := by
    rw [Fintype.card_coe]
    have r := F.room
    have b := Finset.card_le_univ T
    omega
  have bound := extra (F.form_clear T i) small le (shared q u) (clean_le _ _ _)
    (fun x y => good x 0 (F.core_case hi hj ne _ y) (Or.inl (mul_zero _))) z pre _ val
  rwa [Fintype.card_coe] at bound

end
end VerifierLift.Fraction.Frame
