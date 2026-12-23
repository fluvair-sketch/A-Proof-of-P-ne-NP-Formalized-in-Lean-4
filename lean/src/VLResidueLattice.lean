import VLResidueGroup
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
The ambient quotient is real space modulo 2^q times the integer
lattice. A height-h matrix has finite image on the integer lattice
even when its real rectangular factors are irrational.
-/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open Module LinearMap
open PNP
variable {I J V W : Type} [AddCommGroup V] [AddCommGroup W] {q h : ℕ}

abbrev Z (I : Type) := I → ℤ
abbrev R (I : Type) := I → ℝ
def emb (I : Type) : Z I →ₗ[ℤ] R I where
  toFun z := fun i => (z i:ℝ)
  map_add' := by intros;funext i;simp
  map_smul' := by intros;funext i;simp

theorem emb_inj : Function.Injective (emb I) := by
  intro x y e;funext i
  have h : (x i:ℝ)=(y i:ℝ) := congrFun e i
  exact_mod_cast h

def lattice (I : Type) (q : ℕ) := range ((2^q:ℕ) • emb I)
abbrev Space (I : Type) (q : ℕ) := (R I) ⧸ lattice I q
def proj (I : Type) (q : ℕ) : R I →ₗ[ℤ] Space I q := (lattice I q).mkQ
def reduce (I : Type) (q : ℕ) : Z I →ₗ[ℤ] Space I q := (proj I q).comp (emb I)
def integers (I : Type) (q : ℕ) := range (reduce I q)

theorem mod0 {x : R I} : proj I q x=0 ↔ ∃ z : Z I, (2^q:ℕ) • emb I z=x := by
  rw [proj,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem unit0 {x : Z I} : reduce I q x=0 ↔ ∃ z : Z I, (2^q:ℕ) • z=x := by
  change proj I q (emb I x)=0 ↔ _
  rw [mod0]
  exact exists_congr fun z => by rw [← map_nsmul,emb_inj.eq_iff]

section Period
variable [Module.Finite ℤ V] [Module.Free ℤ V]

theorem period (f : V →ₗ[ℤ] W) (m : ℕ) (all : ∀ x, f (m • x)=0) :
    Nat.card (range f) ∣ m^finrank ℤ V := by
  have le : (nsmulAddMonoidHom (α:=V) m).range ≤ f.toAddMonoidHom.ker := by
    rintro _ ⟨x,rfl⟩
    exact all x
  have h := AddSubgroup.index_dvd_of_le le
  rw [AddSubgroup.index_ker,AddSubgroup.index_range_nsmul] at h
  exact h

theorem exact_period (f : V →ₗ[ℤ] W) (m : ℕ)
    (h : ∀ x, f x=0 ↔ ∃ y : V, m • y=x) : Nat.card (range f) = m^finrank ℤ V := by
  have eq : f.toAddMonoidHom.ker=(nsmulAddMonoidHom (α:=V) m).range := by
    ext x
    exact h x
  have v := congrArg AddSubgroup.index eq
  rw [AddSubgroup.index_ker,AddSubgroup.index_range_nsmul] at v
  exact v

end Period

variable [Fintype I]

theorem size (I : Type) [Fintype I] (q : ℕ) :
    Nat.card (integers I q)=2^(q*Fintype.card I) := by
  have h := exact_period (reduce I q) (2^q) (fun _ => unit0)
  rwa [finrank_pi,← pow_mul] at h

theorem finite_integers (I : Type) [Fintype I] (q : ℕ) : Finite (integers I q) :=
  Nat.finite_of_card_ne_zero (by rw [size];positivity)

def act (A : Matrix J I ℝ) : Z I →ₗ[ℤ] R J :=
  (A.mulVecLin.restrictScalars ℤ).comp (emb I)
def send (q : ℕ) (A : Matrix J I ℝ) := (proj J q).comp (act A)
def image (q : ℕ) (A : Matrix J I ℝ) := range (send q A)

theorem apply_act (A : Matrix J I ℝ) (z : Z I) (i : J) :
    act A z i = ∑ j, A i j*(z j:ℝ) := rfl

theorem add_act (A B : Matrix J I ℝ) : act (A+B)=act A+act B := by
  apply LinearMap.ext;intro z;funext i
  simp only [apply_act,Matrix.add_apply,add_mul,Finset.sum_add_distrib,LinearMap.add_apply,Pi.add_apply]

theorem add_send (A B : Matrix J I ℝ) : send q (A+B)=send q A+send q B := by
  apply LinearMap.ext;intro z
  rw [send,add_act,LinearMap.comp_apply,LinearMap.add_apply,map_add];rfl

theorem clear {A : Matrix J I ℝ}
    (hA : ∀ i j, ∃ v : ℤ, (2:ℝ)^h * A i j=(v:ℝ)) (x : Z I) :
    ∃ z : Z J, emb J z=(2^h:ℕ) • act A x := by
  choose v hv using hA
  refine ⟨fun i => ∑ j, v i j*x j,?_⟩
  funext i
  change ((∑ j, v i j*x j : ℤ):ℝ) = (2^h:ℕ) • act A x i
  simp only [apply_act,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,Finset.mul_sum,
    ← mul_assoc,hv,Int.cast_sum,Int.cast_mul]

/-- The saturated integer kernel survives modulo every power of two. -/
theorem saturated (q : ℕ) (f : Z I →ₗ[ℤ] R J) :
    Nat.card ((ker f).map (reduce I q))=2^(q*finrank ℤ (ker f)) := by
  rw [← LinearMap.range_domRestrict,pow_mul]
  apply exact_period
  intro x
  change reduce I q x.val=0 ↔ _
  rw [unit0]
  constructor
  · rintro ⟨y,hy⟩
    have z : (2^q:ℕ) • f y=0 := by rw [← map_nsmul,hy];exact x.property
    have a : f y=0 := by
      funext i
      have e : (2^q:ℕ) • (f y i)=0 := congrFun z i
      rw [nsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (by positivity)
    exact ⟨⟨y,a⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩

end
end VerifierLift.Residue
