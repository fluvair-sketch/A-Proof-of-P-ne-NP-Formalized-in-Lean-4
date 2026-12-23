import VLResiduePrice

/-! Integral left and right factors preserve residue information in
the required direction. A two-sided identity extraction certifies the
full number of distinguishable integral residue vectors. -/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open LinearMap PNP
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {q : ℕ}

def realMap (A : Matrix J I ℝ) := A.mulVecLin.restrictScalars ℤ

theorem int_input {A : Matrix J I ℝ} (h : Clear 0 A) (x : Z I) :
    ∃ y : Z J, emb J y=act A x := by
  simpa only [pow_zero,one_smul] using clear h x

theorem respects {A : Matrix J I ℝ} (h : Clear 0 A) :
    lattice I q ≤ (lattice J q).comap (realMap A) := by
  rintro v ⟨x,rfl⟩
  obtain ⟨y,eq⟩ := int_input h x
  refine ⟨y,?_⟩
  change (2^q:ℕ) • emb J y = realMap A ((2^q:ℕ) • emb I x)
  rw [eq,map_nsmul];rfl

def descend (q : ℕ) {A : Matrix J I ℝ} (h : Clear 0 A) :
    Space I q →ₗ[ℤ] Space J q :=
  (lattice I q).mapQ (lattice J q) (realMap A) (respects h)

theorem descend_at {A : Matrix J I ℝ} (h : Clear 0 A) (x : R I) :
    descend q h (proj I q x)=proj J q (A.mulVecLin x) := rfl

theorem on_input {A : Matrix J I ℝ} (h : Clear 0 A) (x : Z I) :
    descend q h (reduce I q x)=send q A x := rfl

theorem image_eq {A : Matrix J I ℝ} (h : Clear 0 A) (q : ℕ) :
    (integers I q).map (descend q h) = image q A := by
  rw [integers,← LinearMap.range_comp]
  rfl

theorem in_group {A : Matrix J I ℝ} (h : Clear 0 A) : image q A ≤ integers J q := by
  rintro v ⟨x,rfl⟩
  obtain ⟨y,eq⟩ := int_input h x
  exact ⟨y,congrArg (proj J q) eq⟩

theorem identity (I : Type) [Fintype I] [DecidableEq I] (q : ℕ) :
    image q (1 : Matrix I I ℝ)=integers I q := by
  have e : send q (1 : Matrix I I ℝ)=reduce I q := by
    apply LinearMap.ext;intro z
    change proj I q ((1 : Matrix I I ℝ).mulVecLin (emb I z))=proj I q (emb I z)
    rw [Matrix.mulVecLin_one];rfl
  rw [image,e];rfl

theorem nilpotent {A : Matrix I I ℝ} (h : Clear 0 A) (nil : A*A=0)
    (z : Space I q) : descend q h (descend q h z)=0 := by
  obtain ⟨x,rfl⟩ := (lattice I q).mkQ_surjective z
  change descend q h (descend q h (proj I q x))=0
  rw [descend_at,descend_at]
  change proj I q ((A.mulVecLin.comp A.mulVecLin) x)=0
  rw [← Matrix.mulVecLin_mul,nil,Matrix.mulVecLin_zero,LinearMap.zero_apply,map_zero]

theorem step_mul (A : Matrix K J ℝ) (B : Matrix J I ℝ) (x : Z I) :
    act (A*B) x = A.mulVecLin (act B x) := by
  change (A*B).mulVecLin (emb I x) = _
  rw [Matrix.mulVecLin_mul];rfl

theorem product_left (A : Matrix K J ℝ) (B : Matrix J I ℝ) (ha : Clear 0 A) :
    image q (A*B)=(image q B).map (descend q ha) := by
  have eq : send q (A*B)=(descend q ha).comp (send q B) := by
    apply LinearMap.ext;intro z
    rw [send,send,LinearMap.comp_apply,step_mul];rfl
  rw [image,eq,LinearMap.range_comp];rfl

theorem product_right (A : Matrix K J ℝ) (B : Matrix J I ℝ) (hb : Clear 0 B) :
    image q (A*B) ≤ image q A := by
  rintro v ⟨x,rfl⟩
  obtain ⟨w,hw⟩ := int_input hb x
  refine ⟨w,?_⟩
  change proj K q (A.mulVecLin (emb J w))=proj K q (act (A*B) x)
  rw [hw,step_mul]

theorem map_count {V W : Type} [AddCommGroup V] [AddCommGroup W] (U : Submodule ℤ V)
    [Finite U] (f : V →ₗ[ℤ] W) : Nat.card (U.map f) ≤ Nat.card U := by
  have t := restrict f U
  let _ : Finite ↥(U ⊓ ker f) := finite_of inf_le_left
  exact (Nat.le_mul_of_pos_left _ (Nat.card_pos (α:=↥(U ⊓ ker f)))).trans_eq t

/-- Full-dimensional extraction on r independent coordinates. -/
def Dual (D : Matrix J I ℝ) (Y : Type) [Fintype Y] [DecidableEq Y] :=
  ∃ (L : Matrix Y J ℝ) (B : Matrix I Y ℝ),
    Clear 0 L ∧ Clear 0 B ∧ L*(D*B)=1

theorem volume {D : Matrix J I ℝ} (d : Clear 0 D) [DecidableEq K] (dual : Dual D K)
    (q : ℕ) : 2^(q*Fintype.card K) ≤ Nat.card (image q D) := by
  obtain ⟨L,B,a,b,eq⟩ := dual
  let _ : Finite (image q D) := (bound d q).1
  have sub := product_right (q:=q) D B b
  let _ : Finite (image q (D*B)) := finite_of sub
  have h := (map_count (image q (D*B)) (descend q a)).trans (mono sub)
  rwa [← product_left _ _ a,eq,identity,size] at h

end
end VerifierLift.Residue
