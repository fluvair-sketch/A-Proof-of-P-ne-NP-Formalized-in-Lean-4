import VLFractionKeep

/-!
Two named directions i,j. One dyadic projector removes one more
rank from each of the two triangular prices. Its s-bit denominator
is paid once in each bill. The aggregate error is exactly zero.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {E q : ℕ}

theorem retained {u : Book E} {D A B : Square E} {x : Z (Slot E)}
    (change : DefectBill.change u.run=D) (a : paid u.first=A) (b : paid u.second=B)
    (total : proj (Slot E) q ((1-(A+B)) *ᵥ emb _ x)=0)
    (second : proj (Slot E) q ((D-B) *ᵥ emb _ x)=0) :
    reduce (Slot E) q x ∈ shared q u := by
  have t : send q (1-(A+B)) x=0 := total
  have r : send q (D-B) x=0 := second
  unfold shared
  rw [change,a,b]
  refine ⟨x,⟨?_,r⟩,rfl⟩
  change send q (1-D-A) x=0
  rw [show 1-D-A = (1-(A+B))-(D-B) by abel,sub_send,LinearMap.sub_apply,t,r,sub_zero]

namespace Frame
variable {R : Type} [DecidableEq R] [Fintype R] (F : Frame E R)
  {T : Finset R} {i j k : R} {s : ℕ}

def vector (i j : R) (s : ℕ) := F.l i+tiny s • F.h j
def adjust (j : R) (s : ℕ) (w : Vec E) :=
  vecMulVec (F.v j-tiny s • w) (F.h j)

def one (T : Finset R) (i j : R) (s : ℕ) :=
  F.core T i {j}+F.adjust j s (F.w i)
def two (T : Finset R) (i j : R) (s : ℕ) :=
  F.rest T+vecMulVec (F.w i) (F.vector i j s)

omit [Fintype R] in
theorem vec_height (i j : R) (s : ℕ) : height s (F.vector i j s) :=
  ((F.l0 i).raise (Nat.zero_le _)).add ((F.h0 j).divide _)

omit [Fintype R] in
theorem adjust_price (j : R) (q s : ℕ) {w : Vec E} (a : height 0 w) :
    quote q (F.adjust j s w) (q+s) :=
  cost_one (((F.v0 j).raise (Nat.zero_le _)).sub (a.divide s)) (F.h0 j) q

theorem unperturbed (T : Finset R) (i j : R) (s : ℕ) :
    F.one T i j s+F.two T i j s=1 := by
  ext a b
  simp only [one,two,core,adjust,vector,remove,Finset.sum_singleton,Matrix.add_apply,
    Matrix.sub_apply,vecMulVec_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype R] in
theorem read_vector {x : Vec E} {r : ℝ} (good : F.meets T i j s x r) :
    F.vector i j s ⬝ᵥ x=F.h i ⬝ᵥ x := by
  rw [vector,add_dotProduct,smul_dotProduct,smul_eq_mul,good.2.1,← mul_assoc,mul_comm (tiny s),
    cancel,one_mul,good.1]

theorem returns (u : Book E) (target : DefectBill.change u.run=F.total)
    (hi : i∈T) (hj : j∈T) (ne : j≠i) (le : s≤q)
    (a : paid u.first=F.one T i j s) (b : paid u.second=F.two T i j s) :
    keeps u q T.card s := by
  apply F.retain hi hj ne le
  intro x r good turn
  apply retained target a b
  · rw [F.unperturbed,sub_self,zero_mulVec,map_zero]
  · rw [sub_mulVec,F.selected hi hj ne good,two,add_mulVec,outer,F.read_vector good,good.1,
        add_sub_cancel_left]
    rcases turn with n|n
    · rw [n,zero_smul,map_zero]
    · rw [n];exact multiple (F.w0 _) q

theorem achieved (t : Run E) (same : DefectBill.change t=F.total)
    (hi : i∈T) (hj : j∈T) (ne : j≠i) (le : s≤q) :
    ∃ u : Book E, u.run=t ∧ Accurate u q ∧ u.first.L+u.second.L=0 ∧
      keeps u q T.card s ∧ u.total q ≤ q*(2^E-T.card+Fintype.card R)+2*s := by
  have sub : ({j} : Finset R)⊆T := Finset.singleton_subset_iff.mpr hj
  have left := (F.cost_core q i sub).add (F.adjust_price j q s (F.w0 i))
  have right := (F.cost_rest q T).add (cost_one (F.w0 i) (F.vec_height i j s) q)
  have s1 : quote q (F.one T i j s) (q*(2^E-2)+(q+s)) := by
    rw [Finset.card_singleton] at left;exact left
  have s2 : quote q (F.two T i j s) (q*(Fintype.card R-T.card)+(q+s)) := by
    simpa only [Nat.zero_add,two] using right
  obtain ⟨u,m,a,b,e,ok,price⟩ := book s1 s2 t
    (by intro x y;rw [F.unperturbed,sub_self,Matrix.zero_apply,abs_zero];positivity)
  refine ⟨u,m,ok,by rw [e,F.unperturbed,sub_self],F.returns _ (by rw [m,same]) hi hj ne le a b,?_⟩
  have capacity := F.room
  have j0 : 0<Fintype.card R := Fintype.card_pos_iff.mpr ⟨i⟩
  have limit := Finset.card_le_univ T
  have sum : 2^E-T.card+Fintype.card R = (2^E-2)+(Fintype.card R-T.card)+2 := by omega
  rw [sum,Nat.mul_add,Nat.mul_add]
  exact price.trans (by omega)

end Frame
end
end VerifierLift.Fraction
