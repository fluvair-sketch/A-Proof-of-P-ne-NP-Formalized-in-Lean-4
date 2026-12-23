import VLFractionTurn

/-!
A third direction changes the answer. Insert an integer Q-multiple
into the left vector of a rank-one term already carrying the 1/Q
height. A second term now pays only s bits. This exactly attains
the counting bound for non-integral retention levels when b ≥ 3.
-/
namespace VerifierLift.Fraction.Frame
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {R : Type} [DecidableEq R] [Fintype R] {E q s : ℕ}
  (F : Frame E R) {T : Finset R} {i j k : R}

def tilted (i k : R) (q : ℕ) := F.w i+(2:ℝ)^q • F.v k
def test (i j k : R) (q s : ℕ) := F.vector i j s+tiny q • F.h k
def left (T : Finset R) (i j k : R) (q s : ℕ) :=
  F.core T i {j,k}+F.adjust j s (F.tilted i k q)
def right (T : Finset R) (i j k : R) (q s : ℕ) :=
  F.rest T + vecMulVec (F.tilted i k q) (F.test i j k q s)
def batch (i k : R) (q : ℕ) := -(2:ℝ)^q • vecMulVec (F.v k) (F.l i)
def perturb (i k : R) (q : ℕ) := -tiny q • vecMulVec (F.w i) (F.h k)

theorem tilted_int (i k : R) (q : ℕ) : height 0 (F.tilted i k q) :=
  (F.w0 i).add ((F.v0 k).power q)

theorem test_height (i j k : R) (le : s≤q) : height q (F.test i j k q s) :=
  ((F.vec_height _ _ _).raise le).add ((F.h0 k).divide q)

theorem batch_multiple (i k : R) (q : ℕ) : Determinant.Divisible q (F.batch i k q) := by
  have int : Clear 0 (vecMulVec (F.v k) (F.l i)) := dyad (F.v0 _) (F.l0 _)
  intro a b
  obtain ⟨z,e⟩ := int a b
  rw [pow_zero,one_mul] at e
  exact ⟨-z,by rw [batch,Matrix.smul_apply,smul_eq_mul,e,Int.cast_neg,neg_mul,mul_neg]⟩

theorem perturb_small (bound : F.bounded) (i k : R) (q : ℕ) (a b : Slot E) :
    |F.perturb i k q a b|≤1/2^q := by
  rw [perturb,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,abs_mul,abs_neg,
    abs_of_pos (by unfold tiny;positivity : 0<tiny q)]
  exact mul_le_of_le_one_right (by unfold tiny;positivity) (bound _ _ _ _)

set_option maxHeartbeats 650000 in
theorem sum (T : Finset R) (i : R) (ne : j≠k) (q s : ℕ) :
    F.left T i j k q s + F.right T i j k q s + F.batch i k q + F.perturb i k q=1 := by
  have e : j∉({k}:Finset R) := by simpa using ne
  ext a b
  simp only [left,right,core,adjust,tilted,test,vector,remove,Finset.sum_insert e,
    Finset.sum_singleton,batch,perturb,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,vecMulVec_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have z := congrArg (fun t : ℝ => t * (F.v k a * F.h k b)) (cancel q)
  change 2^q*tiny q*(F.v k a*F.h k b)=(1:ℝ)*(F.v k a*F.h k b) at z
  linarith only [z]

theorem error {x : Vec E} {r : ℝ} (hi : i∈T) (hj : j∈T) (hk : k∈T)
    (ji : j≠i) (ki : k≠i) (kj : k≠j) (good : F.meets T i j s x r) :
    (F.total - F.right T i j k q s) *ᵥ x =
      ((2:ℝ)^s*r) • F.w j - ((2:ℝ)^q*(F.h i ⬝ᵥ x)) • F.v k := by
  rw [sub_mulVec,F.selected hi hj ji good,right,add_mulVec,outer,test,add_dotProduct,
    F.read_vector good,smul_dotProduct,smul_eq_mul,good.2.2 k hk ki kj,mul_zero,add_zero,
    tilted,smul_add,smul_smul,mul_comm (F.h i ⬝ᵥ x) ((2:ℝ)^q),← good.1]
  abel

theorem returns3 (u : Book E) (target : DefectBill.change u.run=F.total)
    (hi : i∈T) (hj : j∈T) (hk : k∈T) (ji : j≠i) (ki : k≠i) (kj : k≠j)
    (le : s≤q) (a : paid u.first=F.left T i j k q s)
    (b : paid u.second=F.right T i j k q s) :
    keeps u q T.card s := by
  apply F.retain hi hj ji le
  intro x r good turn
  apply retained target a b
  · have h := F.sum T i (Ne.symm kj) q s
    have e : 1-(F.left T i j k q s+F.right T i j k q s) =
        F.batch i k q+F.perturb i k q := by rw [← h];abel
    have zero : F.perturb i k q *ᵥ emb _ x=0 := by
      rw [perturb,smul_mulVec,outer,good.2.2 k hk ki kj,zero_smul,smul_zero]
    rw [e,add_mulVec,zero,add_zero]
    change send q (F.batch i k q) x=0
    rw [(big (F.batch_multiple i k q)).2,LinearMap.zero_apply]
  · rw [F.error hi hj hk ji ki kj good,map_sub,project (F.v0 k) (coefficient (F.h0 i) x),sub_zero]
    rcases turn with z|z
    · rw [z,zero_smul,map_zero]
    · rw [z];exact multiple (F.w0 _) q

theorem best (bound : F.bounded) (t : Run E) (same : DefectBill.change t=F.total)
    (hi : i∈T) (hj : j∈T) (hk : k∈T) (ji : j≠i) (ki : k≠i) (kj : k≠j) (le : s≤q) :
    ∃ u : Book E, u.run=t ∧ Accurate u q ∧ keeps u q T.card s ∧
      u.first.G+u.second.G=F.batch i k q ∧
      u.first.L+u.second.L=F.perturb i k q ∧
      u.total q ≤ q*(2^E-T.card+Fintype.card R)+s := by
  have sub : ({j,k}:Finset R)⊆T :=
    Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk)
  have c := F.tilted_int i k q
  have cost := (F.cost_core q i sub).add (F.adjust_price j q s c)
  have quote1 : quote q (F.left T i j k q s) (q*(2^E-3)+(q+s)) := by
    rw [Finset.card_pair (Ne.symm kj)] at cost
    exact cost
  have quote2 : quote q (F.right T i j k q s) (q*(Fintype.card R-T.card)+(q+q)) :=
    by simpa only [Nat.zero_add,right] using (F.cost_rest q T).add (cost_one c (F.test_height i j k le) q)
  obtain ⟨u,e,a,b,g,l,ok,p⟩ := honest quote1 quote2 t (F.sum _ _ (Ne.symm kj) _ _)
    (F.batch_multiple _ _ _) (F.perturb_small bound _ _ _)
  have size := F.room
  have both : 2≤Fintype.card R := by
    have l := Finset.card_le_univ ({j,k}:Finset R)
    rwa [Finset.card_pair (Ne.symm kj)] at l
  have cap := Finset.card_le_univ T
  refine ⟨u,e,ok,F.returns3 _ (by rw [e,same]) hi hj hk ji ki kj le a b,g,l,?_⟩
  have eq : 2^E-T.card+Fintype.card R=(2^E-3)+(Fintype.card R-T.card)+3 := by omega
  rw [eq,Nat.mul_add,Nat.mul_add]
  exact p.trans (by omega)

end
end VerifierLift.Fraction.Frame
