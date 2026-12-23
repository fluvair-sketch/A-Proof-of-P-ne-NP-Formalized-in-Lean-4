import FWSquareExtra

/-! One distinguished true comparison. Times can repeat and the chosen
    comparison need not be the chronologically largest. Empty bins are
    allowed, in particular when another comparison occurs at the same time. -/
namespace FinalWeave.SourceBins
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareMask (Cell part seen probe bit_eq)
open scoped Classical
noncomputable section

variable {E j l h : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)
    (times : Fin h → ℕ) (last : Fin h)

def low (times : Fin h → ℕ) (last : Fin h) :=
  Finset.univ.filter (fun k => times k ≤ times last)

theorem at_last : last ∈ low times last := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩

theorem time (x : Slot E) (k : Fin h) :
    k ∈ seen r times x ↔ times k ≤ r.clock x + 1 := by
  rw [seen,Finset.mem_filter,Press.time_iff]
  simp

theorem nest (x : Slot E) :
    (last ∈ seen r times x → low times last ⊆ seen r times x) ∧
    (last ∉ seen r times x → seen r times x ⊆ (low times last).erase last) := by
  constructor
  · intro hit k hk
    exact (time r times x k).mpr ((Finset.mem_filter.mp hk).2.trans
      ((time r times x last).mp hit))
  intro miss k hk
  have lt := ((time r times x k).mp hk).trans_lt
    (lt_of_not_ge (mt (time r times x last).mpr miss))
  exact Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ hk),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.le⟩⟩

theorem sizes (x : Slot E) :
    ((seen r times x).card=(low times last).card ↔ seen r times x=low times last) ∧
    ((seen r times x).card=((low times last).erase last).card ↔
      seen r times x=(low times last).erase last) := by
  have proper := Finset.card_lt_card (Finset.erase_ssubset (at_last times last))
  obtain ⟨high,small⟩ := nest r times last x
  refine ⟨⟨fun eq => ?_,congrArg Finset.card⟩,⟨fun eq => ?_,congrArg Finset.card⟩⟩
  · by_cases hit : last∈seen r times x
    · exact (Finset.eq_of_subset_of_card_le (high hit) eq.le).symm
    have bound := Finset.card_le_card (small hit)
    omega
  by_cases hit : last∈seen r times x
  · have bound := Finset.card_le_card (high hit)
    omega
  exact Finset.eq_of_subset_of_card_le (small hit) eq.ge

private theorem oriented (x y : Slot E) (a : last ∈ seen r times x)
    (b : last ∉ seen r times y)
    (same : ∀ k, k≠last → (k ∈ seen r times x ↔ k ∈ seen r times y)) :
    seen r times x=low times last ∧ seen r times y=(low times last).erase last := by
  have first := (nest r times last x).1 a
  have second := (nest r times last y).2 b
  refine ⟨Finset.Subset.antisymm ?_ first,Finset.Subset.antisymm second ?_⟩
  · intro k hk
    by_cases eq : k=last
    · exact eq.symm ▸ at_last times last
    exact (Finset.mem_erase.mp (second ((same k eq).mp hk))).2
  intro k hk
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
  exact (same k ne).mp (first mem)

theorem pattern (x : Cell E) :
    (∀ k, probe r x (times k) = decide (k=last)) ↔
    (seen r times x.1=low times last ∧ seen r times x.2=(low times last).erase last) ∨
    (seen r times x.1=(low times last).erase last ∧ seen r times x.2=low times last) := by
  have read (k : Fin h) : probe r x (times k)=
      (decide (k∈seen r times x.1) ^^ decide (k∈seen r times x.2)) := by
    simp only [probe,bit_eq,seen,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [read]
  constructor
  · intro all
    have eq (k : Fin h) (ne : k≠last) :
        k∈seen r times x.1 ↔ k∈seen r times x.2 := by
      have w := all k
      by_cases l : k∈seen r times x.1 <;> by_cases d : k∈seen r times x.2 <;>
        simp [l,d,ne] at w ⊢
    have w := all last
    by_cases l : last∈seen r times x.1
    · have d : last∉seen r times x.2 := fun h => by simp [l,h] at w
      exact .inl (oriented r times last _ _ l d eq)
    have d : last∈seen r times x.2 := by
      by_contra h
      simp [l,h] at w
    exact .inr (oriented r times last _ _ d l (fun k ne => (eq k ne).symm)).symm
  intro state k
  rcases state with ⟨l,d⟩|⟨l,d⟩ <;> rw [l,d] <;>
    by_cases eq : k=last
  · subst k; simp [at_last]
  · simp [Finset.mem_erase,eq]
  · subst k; simp [at_last]
  · simp [Finset.mem_erase,eq]

theorem bins :
    ∃ i j : Fin (h+1), i≠j ∧ ∀ x : Cell E,
      (∀ k, probe r x (times k) = decide (k=last)) ↔
        ((part r times x.1=i ∧ part r times x.2=j) ∨
         (part r times x.1=j ∧ part r times x.2=i)) := by
  let L := low times last
  let i : Fin (h+1) := ⟨L.card,Nat.lt_succ_of_le (by simpa using Finset.card_le_univ L)⟩
  let z : Fin (h+1) := ⟨(L.erase last).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (L.erase last))⟩
  have left (y : Slot E) : part r times y=i ↔ seen r times y=L :=
    Fin.ext_iff.trans (sizes r times last y).1
  have right (y : Slot E) : part r times y=z ↔ seen r times y=L.erase last :=
    Fin.ext_iff.trans (sizes r times last y).2
  refine ⟨i,z,?_,fun x => ?_⟩
  · have less : z.val < i.val := Finset.card_lt_card (Finset.erase_ssubset (at_last times last))
    exact fun e => less.ne (congrArg Fin.val e.symm)
  rw [left,right,right,left]
  exact pattern r times last x

end
end FinalWeave.SourceBins
#print axioms FinalWeave.SourceBins.pattern
#print axioms FinalWeave.SourceBins.bins
