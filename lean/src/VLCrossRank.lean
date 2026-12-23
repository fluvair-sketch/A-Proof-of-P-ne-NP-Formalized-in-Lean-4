import ActualBook

/-!
Support versus rank for a square real matrix with unit diagonal.
Greedily take a row with the smallest original support. Delete its
entire support and keep the pivot. The selected principal rows can
realize every target, including when the matrix is not symmetric.
-/
namespace VerifierLift.Cross
noncomputable section
open scoped Classical
open Matrix
variable {I : Type} [Fintype I] {A B : Matrix I I ℝ} {S : Finset I} {i : I}

def neighbors (A : Matrix I I ℝ) (i : I) := Finset.univ.filter fun j => A i j≠0
def degree (A : Matrix I I ℝ) (i : I) := (neighbors A i).card
def span (A : Matrix I I ℝ) (S : Finset I) :=
  ∀ y : I → ℝ, ∃ x : I → ℝ, (∀ j∉S, x j=0) ∧ ∀ i∈S, ∑ j, A i j*x j=y i

theorem diag (one : ∀ j, A j j=1) (i : I) : i∈neighbors A i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [one];exact one_ne_zero⟩

theorem degree_pos (one : ∀ j, A j j=1) (i : I) : 0 < (degree A i:ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,diag one i⟩)

theorem enlarge (one : ∀ j, A j j=1) (fit : span A S)
    (out : ∀ j∈S, j∉neighbors A i) : span A (insert i S) := by
  intro y
  obtain ⟨x,supp,ok⟩ := fit (fun j => y j - A j i*y i)
  let z := fun j => x j + if j=i then y i else 0
  have add (t : I) : (∑ j, A t j*z j) = (∑ j, A t j*x j)+A t i*y i := by
    simp [z,mul_add,Finset.sum_add_distrib,mul_ite]
  refine ⟨z,?_,?_⟩
  · intro j n
    simp only [Finset.mem_insert,not_or] at n
    simp [z,supp _ n.2,n.1]
  · intro j m
    rw [add]
    rcases Finset.mem_insert.mp m with rfl|b
    · have zc (t : I) : A j t*x t=0 := by
        by_cases a : t∈S
        · have n := out t a
          have eq : A j t=0 := by simpa [neighbors] using n
          rw [eq,zero_mul]
        · rw [supp _ a,mul_zero]
      simp [zc,one]
    · rw [ok _ b,sub_add_cancel]

theorem capacity (fit : span A S) : S.card≤A.rank := by
  let y := fun j : ↥S => fun a : I => if a=j.val then (1:ℝ) else 0
  choose x hx using fun j => fit (y j)
  let L := A.submatrix (fun i : ↥S => i.val) id
  let R : Matrix I (↥S) ℝ := Matrix.of fun i j => x j i
  have eq : L*R=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ a, A i.val a*x j a)=_
    rw [(hx j).2 _ i.property]
    simp [y]
  have h := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_submatrix_le _ _ _)
  rwa [eq,Matrix.rank_one,Fintype.card_coe] at h

def mass (A : Matrix I I ℝ) (S : Finset I) :=
  ∑ i∈S, 1/(degree A i:ℝ)

theorem select (one : ∀ j, A j j=1) (V : Finset I) :
    ∃ S⊆V, span A S ∧ mass A V≤(S.card:ℝ) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,Finset.Subset.refl _,fun _ => ⟨0,by simp,by simp⟩,by simp [mass]⟩
    obtain ⟨i,mem,small⟩ := Finset.exists_min_image V (degree A) ne
    let C := V ∩ neighbors A i
    have sub : C⊆V := Finset.inter_subset_left
    have e : i∈C := Finset.mem_inter.mpr ⟨mem,diag one i⟩
    have sm : V\C ⊂ V := ⟨Finset.sdiff_subset,
      fun h => (Finset.mem_sdiff.mp (h mem)).2 e⟩
    obtain ⟨S,inc,work,le⟩ := ih (V\C) sm
    have out : ∀ j∈S, j∉neighbors A i := by
      intro j hj hit
      have u := Finset.mem_sdiff.mp (inc hj)
      exact u.2 (Finset.mem_inter.mpr ⟨u.1,hit⟩)
    have no : i∉S := fun a => (Finset.mem_sdiff.mp (inc a)).2 e
    have less : mass A C≤1 := by
      calc
        _ ≤ ∑ _j∈C, 1/(degree A i:ℝ) := Finset.sum_le_sum fun j h =>
          one_div_le_one_div_of_le (degree_pos one _) (Nat.cast_le.mpr (small j (sub h)))
        _ = (C.card:ℝ)/(degree A i:ℝ) := by
          rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
        _ ≤ 1 := (div_le_one (degree_pos one i)).mpr (Nat.cast_le.mpr
          (Finset.card_le_card (show C⊆neighbors A i from Finset.inter_subset_right)))
    refine ⟨insert i S,Finset.insert_subset mem (inc.trans Finset.sdiff_subset),
      enlarge one work out,?_⟩
    rw [Finset.card_insert_of_notMem no,Nat.cast_add,Nat.cast_one]
    have eq : mass A (V\C)+mass A C=mass A V := Finset.sum_sdiff sub
    exact eq.symm.trans_le (add_le_add le less)

theorem harmonic (one : ∀ j, A j j=1) : mass A Finset.univ ≤ (A.rank:ℝ) := by
  obtain ⟨S,_,h,le⟩ := select one Finset.univ
  exact le.trans (Nat.cast_le.mpr (capacity h))

def support (A : Matrix I I ℝ) := ∑ i, degree A i

theorem sparse_rank (one : ∀ j, A j j=1) :
    Fintype.card I ^ 2 ≤ support A * A.rank := by
  let N : ℝ := Fintype.card I
  let S : ℝ := support A
  rcases isEmpty_or_nonempty I with e | e
  · simp
  have positive : 0<S := by
    unfold S support
    exact Nat.cast_pos.mpr (Finset.sum_pos (fun i _ => Finset.card_pos.mpr ⟨i,diag one i⟩) Finset.univ_nonempty)
  have row (i : I) :
      2*N*S ≤ S^2 * (1/(degree A i:ℝ)) + N^2*(degree A i:ℝ) := by
    have b := degree_pos one i
    field_simp
    nlinarith only [sq_nonneg (S-N*(degree A i:ℝ))]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum] at sum
  change N*(2*N*S) ≤ S^2 * mass A Finset.univ + N^2*S at sum
  have cmp := mul_le_mul_of_nonneg_left (harmonic one) (sq_nonneg S)
  have ans : N^2 ≤ S * (A.rank:ℝ) := by
    apply le_of_mul_le_mul_left _ positive
    nlinarith only [sum,cmp]
  unfold N S at ans
  exact_mod_cast ans

end
end VerifierLift.Cross
