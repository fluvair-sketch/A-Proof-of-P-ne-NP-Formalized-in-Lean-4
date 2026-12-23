import KnotSynthesis
import VLOriginalRead

/-!
A positive witness forces an actual cubic obstruction in the first
row of the aligned prefix table. The free padded coordinate matters:
even a unique all-zero witness gives a proper off-diagonal step.
-/
namespace KnotRoundTrip.Corner
open VerifierLift VerifierLift.Aligned
open VerifierLift.Orbit (Sq)
open VerifierLift.Lattice (Big Small Cube place shift hit table)
open scoped Classical
noncomputable section

section Triangular
variable {I : Type} [Fintype I] [PartialOrder I]

def Upper (M : Sq I) := ∀ i j, M i j ≠ 0 → i≤j

theorem square_upper {M : Sq I} (tri : Upper M) : Upper (M*M) := by
  intro i j n
  by_contra bad
  apply n
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : M i b=0
  · rw [h,zero_mul]
  · have z : M b j=0 := Classical.byContradiction fun k => bad ((tri _ _ h).trans (tri _ _ k))
    rw [z,mul_zero]

theorem first_step {M : Sq I} (_tri : Upper M) {i j : I} (ne : i≠j)
    (minimal : ∀ k, M i k≠0 → k≤j → k=i ∨ k=j)
    {R : Sq I} (r : Upper R) : (M*R) i j=M i i*R i j+M i j*R j j := by
  rw [Matrix.mul_apply]
  have sub : ({i,j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset sub]
  · simp [ne]
  · intro k _ off
    by_cases h : M i k=0
    · rw [h,zero_mul]
    by_cases a : R k j=0
    · rw [a,mul_zero]
    exact (off (by simpa using minimal k h (r _ _ a))).elim

theorem diagonal {M : Sq I} (tri : Upper M) (j : I) :
    (M*M) j j=M j j*M j j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  intro i _ ne
  by_cases h : M i j=0
  · rw [h,mul_zero]
  have z : M j i=0 := Classical.byContradiction fun n =>
    ne (le_antisymm (tri i j h) (tri j i n))
  rw [z,zero_mul]

theorem test {M : Sq I} (tri : Upper M) (i : I) (exists' : ∃ j, j≠i ∧ M i j≠0)
    (entries : ∀ j, M i j≠0 → M i j=1)
    (ends : ∀ j, M i j≠0 → M j j=M i i)
    (bit : M i i=0 ∨ M i i=1) :
    ∃ j, j≠i ∧ M i j=1 ∧
      Shear.obstruction M i j=if M i i=0 then 1 else -2 := by
  let good := Finset.univ.filter fun j => j ≠ i ∧ M i j≠0
  have non : good.Nonempty := by
    obtain ⟨j,u,v⟩ := exists'
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,v⟩⟩
  obtain ⟨j,inSet,minimal⟩ := Finset.exists_minimal non
  obtain ⟨diff,on'⟩ := (Finset.mem_filter.mp inSet).2
  have key (k) (h : M i k≠0) (le : k≤j) : k=i ∨ k=j := by
    by_cases e : k=i
    · exact .inl e
    exact .inr (le_antisymm le (minimal (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,h⟩) le))
  refine ⟨j,diff,entries j on',?_⟩
  rw [Shear.obstruction,Matrix.sub_apply,Matrix.mul_assoc,
    first_step tri diff.symm key (square_upper tri),first_step tri diff.symm key tri,
    diagonal tri,ends j on',entries j on']
  rcases bit with h|h <;> norm_num [h]

end Triangular

variable {a n l : ℕ}

def zero (n : ℕ) : Cube n := fun _ => false

theorem forward (V : Cube n → Prop) (T : Finset (Small n l)) :
    Upper (table V T) := by
  intro i j nz
  rw [Lattice.table,Matrix.of_apply,ite_ne_right_iff] at nz
  obtain ⟨⟨t,_,rfl,h,_⟩,_⟩ := nz
  rw [← h]
  intro k
  exact Nat.le_add_right _ _

theorem centre (V : Cube n → Prop) (t : Small n l) :
    table V Finset.univ (place t) (place t)=if V (zero n) then 1 else 0 := by
  have v : shift t (zero n)=place t := by
    funext k
    apply Fin.ext
    simp [shift,zero,place]
  have h := Lattice.at_shift V Finset.univ t (zero n)
  rw [v] at h
  simpa using h

theorem interior {V : Cube n → Prop} {t : Small n l} (at0 : ∀ i, (t i).val=0)
    (large : 2≤l) {j : Big n l} (h : table V Finset.univ (place t) j≠0) :
    ∃ s : Small n l, place s=j := by
  rw [Lattice.at_row] at h
  have eq : shift t (Lattice.decode t j)=j := by
    split at h
    · next ok => exact ok.2.1
    · contradiction
  have small (i) : (j i).val<l := by
    have e := congrArg Fin.val (congrFun eq i)
    simp only [shift,at0] at e
    split at e <;> omega
  exact ⟨fun i => ⟨(j i).val,small i⟩,by funext i; rfl⟩

theorem free (V : Cube a → Prop) (on' : ∃ z,V z) :
    ∃ w, pad V w ∧ ∃ i, w i=true := by
  obtain ⟨z,hz⟩ := on'
  let w := fun j : Fin (dim a) => if h : j.val<a then z ⟨j.val,h⟩ else true
  have e : w ∘ small a=z := by
    funext i
    change (if h : i.val<a then z ⟨i.val,h⟩ else true)=z i
    rw [dite_eq_left i.isLt]
  exact ⟨w,by rw [pad,e];exact hz,⟨a,by unfold dim;omega⟩,dite_eq_right (lt_irrefl a)⟩

theorem visible (t : ℕ) (V : Cube a → Prop) (on' : ∃ z,V z) :
    ∃ i j, j≠i ∧ signal t V i j=1 ∧
      Shear.obstruction (signal t V) i j=if V (zero a) then -2 else 1 := by
  have large : 2 ≤ k t a := by
    have b : 2^2 ≤ 2^width t a := Nat.pow_le_pow_right (by decide)
      (show 2≤width t a from Nat.le_add_left _ _)
    rw [← successor] at b;omega
  let u : Row t a := fun _ => ⟨0,by omega⟩
  let i := place u
  obtain ⟨w,yes,j,hj⟩ := free V on'
  have start : ∃ x, x≠i ∧ signal t V i x≠0 := by
    refine ⟨shift u w,fun e => ?_,?_⟩
    · have b := congrArg Fin.val (congrFun e j)
      simp [shift,i,u,hj,place] at b
    · rw [Aligned.signal,show i=place u from rfl,Lattice.at_shift]
      simp [yes]
  have binary : ∀ x, signal t V i x≠0 → signal t V i x=1 := by
    intro x h
    rw [Aligned.signal,Lattice.table,Matrix.of_apply] at h ⊢
    split at h
    · next positive => exact ite_eq_left positive
    · contradiction
  have same : ∀ x, signal t V i x≠0 → signal t V x x=signal t V i i := by
    intro x h
    obtain ⟨v,rfl⟩ := interior (V:=pad V) (t:=u) (fun _ => rfl) large h
    exact (centre _ _).trans (centre _ _).symm
  have diag : signal t V i i=if V (zero a) then 1 else 0 := centre (pad V) u
  have bit : signal t V i i=0 ∨ signal t V i i=1 := by rw [diag];split <;> simp
  obtain ⟨m,h1,h2,h3⟩ := test (M:=signal t V) (forward _ _) i start binary same bit
  refine ⟨i,m,h1,h2,h3.trans ?_⟩
  rw [diag]
  by_cases b : V (zero a) <;> norm_num [b]

theorem flat_iff (t : ℕ) (V : Cube a → Prop) :
    Shear.YB (signal t V) ↔ ¬∃ z,V z := by
  rw [Shear.criterion]
  constructor
  · intro e z
    obtain ⟨i,j,_,_,h⟩ := visible t V z
    rw [e,Matrix.zero_apply] at h
    split at h <;> norm_num at h
  · intro no
    have missing := mt (preserved V).mp no
    rw [Aligned.signal,Lattice.no_case missing,Shear.obstruction];simp

end
end KnotRoundTrip.Corner
