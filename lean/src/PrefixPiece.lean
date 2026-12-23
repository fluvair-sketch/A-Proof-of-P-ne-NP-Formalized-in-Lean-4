import PrefixParse

/-! Every bit prefix of an accepted candidate is a sequence of whole
clauses followed by a part of one more clause or of the unary tail. -/
namespace Elevator.PrefixParse
open Complexity Complexity.SAT VerifierLift.Count Finset
open scoped Classical
noncomputable section
variable {L : ℕ}

abbrev Tip (L : ℕ) := Triple L ⊕ Fin (L+1)
def fringe : Tip L → Bits
  | .inl t => block [triple t]
  | .inr n => pair [] (List.replicate n.val true)

theorem tip {φ : CNF} {c : Clause} (law : φ.Is3CNF)
    (limit : (CNF.encode φ).length ≤ L) (mem : c ∈ φ) :
    ∃ a : Triple L, triple a=c := by
  have g := (Finset.mem_filter.mp (eligible law limit)).1
  have h := Finset.mem_powerset.mp g (List.mem_toFinset.mpr mem)
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp h
  exact ⟨a,eq⟩

theorem piece {φ : CNF} {n : ℕ} (good : φ.Is3CNF) (small : (CNF.encode φ).length ≤ L)
    (num : n≤L) (i : ℕ) : ∃ (ψ : CNF) (a : Tip L) (j : ℕ),
      ψ.Is3CNF ∧ ψ.encode.length≤(CNF.encode φ).length ∧ j ≤ i ∧
      (pair (CNF.encode φ) (List.replicate n true)).take i = block ψ ++ (fringe a).take j := by
  induction φ generalizing i with
  | nil =>
    refine ⟨[],.inr ⟨n,Nat.lt_succ_of_le num⟩,i,by simp [CNF.Is3CNF],
      Nat.zero_le _,le_rfl,?_⟩
    rfl
  | cons c φ ih =>
    have split : pair (CNF.encode (c::φ)) (List.replicate n true) =
        block [c] ++ pair (CNF.encode φ) (List.replicate n true) := (join [c] φ _).symm
    rw [split]
    by_cases short : i≤(block [c]).length
    · obtain ⟨t,eq⟩ := tip good small (List.mem_cons_self ..)
      refine ⟨[],.inl t,i,by simp [CNF.Is3CNF],Nat.zero_le _,le_rfl,?_⟩
      rw [List.take_append_of_le_length short,fringe,eq]
      rfl
    · obtain ⟨lc,rest⟩ := CNF.is3CNF_cons.mp good
      have size : (CNF.encode [c]).length + (CNF.encode φ).length ≤ L := by
        rw [← List.length_append,← CNF.encode_append];exact small
      obtain ⟨ψ,a,j,h,g,r,e⟩ := ih rest (by omega) (i-(block [c]).length)
      refine ⟨c::ψ,a,j,CNF.is3CNF_cons.mpr ⟨lc,h⟩,?_,by omega,?_⟩
      · change (CNF.encode ([c]++ψ)).length≤(CNF.encode ([c]++φ)).length
        rw [CNF.encode_append,CNF.encode_append,List.length_append,List.length_append];omega
      · rw [List.take_append,List.take_of_length_le (le_of_not_ge short),e,← List.append_assoc]
        have parts : block [c]++block ψ=block (c::ψ) := by
          change block [c]++block ψ=block ([c]++ψ)
          simp only [block,CNF.encode_append,doubleBits,List.flatMap_append]
        rw [parts]

end
end Elevator.PrefixParse
#print axioms Elevator.PrefixParse.piece
