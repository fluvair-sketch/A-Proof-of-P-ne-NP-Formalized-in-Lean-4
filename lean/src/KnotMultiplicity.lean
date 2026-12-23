import KnotCorner

/-! Counts of labelled linked pairs. Every active table entry is a
single prescribed unit. Full-length witnesses are counted without
multiplicity from shorter encodings of the same padded word. -/
namespace KnotRoundTrip.Multiplicity
open VerifierLift VerifierLift.Aligned
open VerifierLift.Lattice (Big Small Cube place shift hit table)
open scoped Classical
noncomputable section
variable {a n l : ℕ}

def good (V : Cube n → Prop) := Finset.univ.filter V

theorem step_iff (V : Cube n → Prop) (A : Finset (Small n l))
    (i j : Big n l) :
    table V A i j ≠ 0 ↔ ∃ u∈A, place u=i ∧ hit V u j := by
  rw [Lattice.table,Matrix.of_apply]
  split <;> simp_all

theorem pairs (V : Cube n → Prop) (A : Finset (Small n l)) :
    (Obstruction.word (table V A)).length=A.card*(good V).card := by
  rw [Obstruction.word,Finset.length_toList,← Finset.card_product]
  symm
  apply Finset.card_bij (fun u _ => (place u.1,shift u.1 u.2))
  · intro u h
    obtain ⟨i,j⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(step_iff _ _ _ _).mpr
      ⟨_,i,rfl,(Lattice.at_column _ _ _).mpr (Finset.mem_filter.mp j).2⟩⟩
  · rintro ⟨u,w⟩ _ ⟨v,z⟩ _ eq
    have f : u=v := Lattice.placed (congrArg Prod.fst eq)
    subst v
    have e : shift u w=shift u z := congrArg Prod.snd eq
    have d := congrArg (Lattice.decode u) e
    rw [Lattice.read_back,Lattice.read_back] at d
    exact Prod.ext rfl d
  · rintro ⟨i,j⟩ h
    obtain ⟨u,m,eq,k,w⟩ := (step_iff _ _ i j).mp (Finset.mem_filter.mp h).2
    exact ⟨(u,Lattice.decode u j),Finset.mem_product.mpr
      ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩,Prod.ext eq k⟩

abbrev Rest (a : ℕ) := {i : Fin (dim a) // i ∉ Set.range (small a)}

def split (a : ℕ) : Fin a ⊕ Rest a ≃ Fin (dim a) :=
  (Equiv.sumCongr (Equiv.ofInjective (small a) (small a).injective)
    (Equiv.refl (Rest a))).trans (Equiv.sumCompl (fun i => i∈Set.range (small a)))

def divideBits (a : ℕ) : Cube (dim a) ≃ Cube a × (Rest a → Bool) :=
  (Equiv.arrowCongr (split a).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem padded (V : Cube a → Prop) :
    (good (pad V)).card=(good V).card*2^(2*a+1) := by
  have size : Fintype.card (Rest a)=2*a+1 := by
    have eq := Fintype.card_congr (split a)
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at eq
    change a+Fintype.card (Rest a)=3*a+1 at eq
    omega
  have eq : (good (pad V)).card =
      (good V ×ˢ (Finset.univ : Finset (Rest a → Bool))).card := by
    apply Finset.card_bij (fun z _ => divideBits a z)
    · intro z h
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _⟩
    · exact fun _ _ _ _ h => (divideBits a).injective h
    · intro z h
      obtain ⟨w,rfl⟩ := (divideBits a).surjective z
      exact ⟨w,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_product.mp h).1).2⟩,rfl⟩
  rw [eq,Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,size]

theorem total (t : ℕ) (V : Cube a → Prop) :
    (Obstruction.word (Aligned.signal t V)).length=gain t a*((good V).card*2^(2*a+1)) := by
  rw [Aligned.signal,pairs,padded,Lattice.full_card];rfl

theorem integral (t : ℕ) (V : Cube a → Prop) :
    Obstruction.read (Obstruction.word (Aligned.signal t V)) = -(Aligned.signal t V) := by
  ext i j
  let l := Finset.univ.filter (fun z : Aligned.Axis t a × Aligned.Axis t a => Aligned.signal t V z.1 z.2 ≠ 0)
  change -(l.toList.count (i,j) : ℝ) = -(Aligned.signal t V i j)
  by_cases h : Aligned.signal t V i j=0
  · have no : (i,j)∉l.toList := by simp [l,h]
    rw [List.count_eq_zero_of_not_mem no,h];simp
  · have hit : (i,j)∈l.toList := by simp [l,h]
    have val : Aligned.signal t V i j=1 := ite_eq_left ((step_iff _ _ _ _).mp h)
    rw [List.nodup_iff_count_eq_one.mp l.nodup_toList _ hit,val];simp

end
end KnotRoundTrip.Multiplicity
