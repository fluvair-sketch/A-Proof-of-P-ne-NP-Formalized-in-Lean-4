import FWRefundTag

/-! Use a partly released plane in place of the full initial table.
    Only the correction rule changes.  Its entries are calculated
    explicitly from the released set without using the target identity. -/
namespace FinalWeave.SquareMask
open CoastlineQ.Own.Cube.OriginCut hiding mask
open PNP.Replay (Slot Square)
open Press (mask)
open Refund (Bank halves)
open scoped Classical
noncomputable section
variable {E : ℕ} (S : Finset (Slot E))

def flag (i : Slot E) : ℝ := if i ∈ S then 1 else 0
def start : Bank E := ⟨mask S,mask S+mask S-1⟩
def credit : Square E := Matrix.of fun i j =>
  4 * flag S i * ((S.card:ℝ) - flag S j)
def turnover : Bank E :=
  let B := start S
  ⟨B.cross-halves (credit S),B.cross+B.cross-B.square⟩

theorem sum_flag : (∑ i, flag S i) = (S.card:ℝ) := by
  simp [flag]

theorem defect (i j : Slot E) :
    (mask S * (1 - mask S)) i j =
      flag S i * (flag S j - (S.card:ℝ)) := by
  rw [Press.defect_row]
  have at_col (k : Slot E) :
      ((1:Square E) - mask S) k j = (if j=k then flag S j else 0) - flag S k := by
    by_cases a : k=j
    · subst k; simp [mask,flag]
    by_cases b : k∈S <;> simp [mask,flag,a,Ne.symm a,b]
  simp_rw [at_col]
  rw [Finset.sum_sub_distrib,sum_flag]
  by_cases h : i∈S <;> simp [flag,h]

theorem scaled :
    credit S = (-4:ℝ) • (mask S*(1-mask S)) := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,defect]
  simp only [credit,Matrix.of_apply]
  ring

theorem output : (start S).square - credit S = 1 := by
  rw [scaled]
  change (mask S+mask S-1)*(mask S+mask S-1)-_ = _
  rw [sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,
      show mask S*(1-mask S)=mask S-mask S*mask S by rw [mul_sub,mul_one]]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem reset : turnover S=start S := by
  let B := start S
  have rel : B.square=B.cross+B.cross-B.code := by
    change B.code*B.code=_
    calc
      _ = B.code*(B.seed+B.seed-1) := rfl
      _ = _ := by rw [mul_sub,mul_one,mul_add];rfl
  have pair : credit S=(B.cross-B.seed)+(B.cross-B.seed) := by
    have out : B.square-credit S=1 := output S
    have ini : B.code=B.seed+B.seed-1 := rfl
    calc
      _ = B.square-1 := by rw [←out];abel
      _ = B.cross+B.cross-B.code-1 := by rw [←rel]
      _ = _ := by rw [ini];abel
  have half : halves (credit S)=B.cross-B.seed := by
    rw [pair,halves,←two_smul ℝ (B.cross-B.seed),smul_smul,
      show (1/2:ℝ)*2=1 by norm_num,one_smul]
  have next : B.cross+B.cross-B.square=B.code := by rw [rel];abel
  change Bank.mk (B.cross-halves (credit S)) (B.cross+B.cross-B.square)=B
  rw [next,half,sub_sub_cancel]

theorem rank_le : (credit S).rank≤1 := by
  let u : Matrix (Slot E) (Fin 1) ℝ := Matrix.of fun i _ => 4 * flag S i
  let v : Matrix (Fin 1) (Slot E) ℝ := Matrix.of fun _ j => (S.card:ℝ)-flag S j
  have eq : credit S=u*v := by
    ext i j
    simp [credit,u,v,Matrix.mul_apply]
  rw [eq]
  exact (Matrix.rank_mul_le_left u v).trans (Matrix.rank_le_width u)

def total : ℝ := ∑ i, ∑ j, credit S i j

theorem square_total :
    total S = 4 * ((2:ℝ)^E - 1) * (S.card:ℝ)^2 := by
  have row (i) : (∑ j, credit S i j) =
      4 * flag S i * ((2:ℝ)^E * (S.card:ℝ) - S.card) := by
    simp only [credit,Matrix.of_apply,←Finset.mul_sum,Finset.sum_sub_distrib,
      sum_flag,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
  unfold total
  simp_rw [row]
  rw [←Finset.sum_mul,←Finset.mul_sum,sum_flag]
  ring

theorem subtract_first :
    total S = 4 * ((2:ℝ)^E - 1) * ((2:ℝ)^E - (Sᶜ.card:ℝ))^2 := by
  have h : (S.card:ℝ) + (Sᶜ.card:ℝ) = (2:ℝ)^E := by
    have num := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at num
    exact_mod_cast num
  rw [square_total,←eq_sub_of_add_eq h]

theorem recover_rows (wide : 0<E) (i : Slot E) :
    i∈S ↔ ∃ j, j≠i ∧ (start S).square i j≠0 := by
  have off (j : Slot E) (ne : j≠i) :
      (start S).square i j=credit S i j := by
    have e := congrArg (fun A : Square E => A i j) (output S)
    simpa [Matrix.one_apply,ne.symm,sub_eq_zero] using e
  constructor
  · intro hit
    have enough : 1<Fintype.card (Slot E) := by
      rw [Fintype.card_fin];exact Nat.one_lt_two_pow wide.ne'
    let _ : Nontrivial (Slot E) := Fintype.one_lt_card_iff_nontrivial.mp enough
    obtain ⟨j,ne⟩ := exists_ne i
    refine ⟨j,ne,?_⟩
    rw [off j ne]
    have num : flag S j < (S.card:ℝ) := by
      unfold flag
      split
      · rename_i mem
        have two : 1<S.card := Finset.one_lt_card.mpr ⟨j,mem,i,hit,ne⟩
        exact_mod_cast two
      exact_mod_cast Finset.card_pos.mpr ⟨i,hit⟩
    have one : flag S i=1 := ite_eq_left hit
    simp only [credit,Matrix.of_apply,one,mul_one]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr num.ne')
  rintro ⟨j,ne,on⟩
  by_contra absent
  rw [off j ne] at on
  simp [credit,flag,absent] at on

theorem credit_injective (wide : 0<E) :
    Function.Injective (credit (E:=E)) := by
  intro A B eq
  have same : (start A).square=(start B).square := by
    have h := output A
    rw [eq] at h
    exact (sub_eq_iff_eq_add.mp h).trans (sub_eq_iff_eq_add.mp (output B)).symm
  ext i
  rw [recover_rows A wide,recover_rows B wide,same]

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.output
#print axioms FinalWeave.SquareMask.reset
#print axioms FinalWeave.SquareMask.rank_le
#print axioms FinalWeave.SquareMask.subtract_first
#print axioms FinalWeave.SquareMask.credit_injective
