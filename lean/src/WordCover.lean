import FixedCover

namespace VerifierLift.Area
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset
variable {n L s : ℕ}

theorem recode (y : List Bool) {n : ℕ} (h : y.length = n) :
    ∃ z : Bin n, List.ofFn z = y := by
  subst n
  exact ⟨y.get,List.ofFn_get y⟩

theorem words (sq : n ≤ s^2) :
    ∃ A : Finset (List Bool), A.card ≤ 2^s * (n+1) ∧
      ∀ x : List Bool, x.length = n → x ∈ ThreeSAT.language →
        ∃ a ∈ A, ThreeSAT.Witness x a := by
  obtain ⟨d,bound,hits⟩ := fixed_cover sq
  let code := fun u : Bin (n+1) => List.ofFn u
  have small : (d.image code).card ≤ d.card := card_image_le
  refine ⟨d.image code,small.trans bound,?_⟩
  intro x len ok
  obtain ⟨z,e⟩ := recode x len
  have okz := e.symm ▸ ok
  obtain ⟨y,mem,hw⟩ := hits z okz
  refine ⟨code y,mem_image_of_mem code mem,?_⟩
  rw [← e]
  exact hw

theorem union_words (sq : L ≤ s^2) :
    ∃ A : Finset (List Bool), A.card ≤ (L+1)^2 * 2^s ∧
      ∀ x : List Bool, x.length ≤ L → x ∈ ThreeSAT.language →
        ∃ a ∈ A, ThreeSAT.Witness x a := by
  have all (n : Fin (L+1)) := words ((Nat.le_of_lt_succ n.isLt).trans sq)
  let d : Fin (L+1) → Finset (List Bool) := fun n => (all n).choose
  have bound (n) : (d n).card ≤ 2^s * (n.val+1) := (all n).choose_spec.1
  refine ⟨univ.biUnion d,?_,fun x le sat => ?_⟩
  · have b : (univ.biUnion d).card ≤ ∑ i, (d i).card := Finset.card_biUnion_le
    refine b.trans ?_
    calc
      _ ≤ ∑ _n : Fin (L+1), 2^s * (L+1) :=
        sum_le_sum (fun i _ => (bound i).trans
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))))
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul];ring
  · let i : Fin (L+1) := ⟨x.length,Nat.lt_succ_of_le le⟩
    obtain ⟨a,mem,h⟩ := (all i).choose_spec.2 x rfl sat
    exact ⟨a,mem_biUnion.mpr ⟨i,mem_univ _,mem⟩,h⟩

end
end VerifierLift.Area
