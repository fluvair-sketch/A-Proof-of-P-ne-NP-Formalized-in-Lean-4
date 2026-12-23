import VLResidueMaps
import Mathlib.Data.Nat.Prime.Basic

/-!
A direct triangular lattice count. At coordinate i, take the smallest
positive pivot of a kernel word supported at or below i. The resulting
digit box injects into the image. This gives a small determinant without
requiring integer matrix normal forms or a chosen basis of the kernel.
-/
namespace VerifierLift.Residue
noncomputable section
open scoped Classical
open LinearMap Finset
variable {I V : Type} [Fintype I] [LinearOrder I] [AddCommGroup V]

def Pivot (f : Z I →ₗ[ℤ] V) (i : I) (d : ℕ) :=
  0<d ∧ ∃ z : Z I, f z=0 ∧ z i=(d:ℤ) ∧ ∀ j, i<j → z j=0

theorem has_pivot (f : Z I →ₗ[ℤ] V) {m : ℕ} (pos : 0<m)
    (all : ∀ z, f (m • z)=0) (i : I) : ∃ d, Pivot f i d := by
  let z : Z I := fun j => if j=i then 1 else 0
  refine ⟨m,pos,m • z,all z,by simp [z],?_⟩
  intro j lt
  simp [z,lt.ne']

def word {d : I → ℕ} (v : ∀ i, Fin (d i)) : Z I := fun i => (v i).val

theorem cancel_digit (f : Z I →ₗ[ℤ] V) (d : I → ℕ)
    (minimal : ∀ i k, Pivot f i k → d i ≤ k)
    (a b : ∀ i, Fin (d i)) (eq : f (word a)=f (word b))
    (i : I) (large : ∀ j, i<j → a j=b j) :
    ¬(b i).val < (a i).val := by
  intro lt
  have p : Pivot f i ((a i).val-(b i).val) := by
    refine ⟨by omega,word a-word b,by rw [map_sub,eq,sub_self],?_,?_⟩
    · change ((a i).val:ℤ)-((b i).val:ℤ)=_
      omega
    · intro j e
      simp [word,large _ e]
  have h := minimal i _ p
  have l := (a i).isLt
  omega

theorem distinct_digits (f : Z I →ₗ[ℤ] V) (d : I → ℕ)
    (minimal : ∀ i k, Pivot f i k → d i ≤ k)
    (a b : ∀ i, Fin (d i)) (eq : f (word a)=f (word b)) : a=b := by
  by_contra diff
  let S := univ.filter fun i => a i ≠ b i
  have ne : S.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp diff
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let i := S.max' ne
  have off : a i ≠ b i := (mem_filter.mp (S.max'_mem ne)).2
  have up (j) (lt : i<j) : a j=b j := by
    by_contra bad
    exact not_lt_of_ge (S.le_max' j (mem_filter.mpr ⟨mem_univ _,bad⟩)) lt
  exact off (Fin.ext (le_antisymm
    (le_of_not_gt (cancel_digit f d minimal a b eq i up))
    (le_of_not_gt (cancel_digit f d minimal b a eq.symm i (fun j h => (up j h).symm)))))

theorem box (f : Z I →ₗ[ℤ] V) [Finite (range f)] {m : ℕ} (pos : 0<m)
    (all : ∀ z, f (m • z)=0) :
    ∃ W : Matrix I I ℤ, (∀ j, f (W.col j)=0) ∧
      0<W.det ∧ W.det.natAbs ≤ Nat.card (range f) := by
  let d (i : I) := Nat.find (has_pivot f pos all i)
  have spec (i : I) : Pivot f i (d i) := Nat.find_spec _
  have minimal (i : I) (k : ℕ) (h : Pivot f i k) : d i ≤ k := Nat.find_min' _ h
  choose z hz using fun i => (spec i).2
  let W := Matrix.of fun i j => z j i
  have upper : W.IsUpperTriangular := fun i j e => (hz j).2.2 i e
  have det : W.det = (∏ i, d i : ℕ) := by
    rw [Matrix.det_of_isUpperTriangular upper,Nat.cast_prod]
    exact prod_congr rfl (fun i _ => (hz i).2.1)
  let enc := fun a : (∀ i, Fin (d i)) =>
    (⟨f (word a),word a,rfl⟩ : range f)
  have inj : Function.Injective enc := fun a b e =>
    distinct_digits f d minimal a b (congrArg Subtype.val e)
  have c := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_pi] at c
  refine ⟨W,fun j => (hz j).1,?_,?_⟩
  · rw [det]
    exact_mod_cast prod_pos (s:=univ) (fun i _ => (spec i).1)
  · rw [det,Int.natAbs_natCast]
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using c

end
end VerifierLift.Residue
