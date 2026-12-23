import VLFractionFrame

/-!
The abstract dual coordinates are available on the actual
two-address shear with the original ordering of replay slots.
-/
namespace VerifierLift.Fraction
noncomputable section
open scoped Classical
open PNP Replay Residue Matrix
variable {E : ℕ} {D I : Type} [DecidableEq I]

theorem dot (i j : Slot E) : e i ⬝ᵥ e j = if i=j then 1 else 0 := by
  rw [dotProduct,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [e,eq_comm]
  · intro k _ h;simp [e,Ne.symm h]

def index (o : Slot E ≃ Port D I) (i : I) (b : Bool) :=
  o.symm (.inr (i,b))

def pairs (o : Slot E ≃ Port D I) (S : Finset I) : Frame E (↥S) where
  w := fun i => e (index o i.val false)+e (index o i.val true)
  v := fun i => e (index o i.val false)
  l := fun i => e (index o i.val true)
  h := fun i => e (index o i.val false)-e (index o i.val true)
  w0 := fun _ => (integer _).add (integer _)
  v0 := fun _ => integer _
  l0 := fun _ => integer _
  h0 := fun _ => (integer _).sub (integer _)
  lw := by intro i j;simp [dotProduct_add,dot,index,o.symm.injective.eq_iff]
  hv := by intro i j;simp [sub_dotProduct,dot,index,o.symm.injective.eq_iff]
  lv := by intro i j;simp [dot,index,o.symm.injective.eq_iff]
  hw := by intro i j;simp [dotProduct_add,sub_dotProduct,dot,index,o.symm.injective.eq_iff]

theorem spot (o : Slot E ≃ Port D I) (i : I) (b : Bool) (z : Slot E) :
    e (index o i b) z=if Sum.inr (i,b)=o z then 1 else 0 := by
  simp only [e,index,Equiv.symm_apply_eq]

theorem bounded (o : Slot E ≃ Port D I) (S : Finset I) : (pairs o S).bounded := by
  intro i j a b
  simp only [pairs,Pi.add_apply,Pi.sub_apply,spot]
  generalize o a=x
  generalize o b=y
  rcases x with x|⟨x,u⟩ <;> rcases y with y|⟨y,v⟩
  · norm_num
  · norm_num
  · norm_num
  by_cases s : i.val=x <;> by_cases t : j.val=y <;> cases u <;> cases v <;> norm_num [s,t]

theorem pair_matrix (o : Slot E ≃ Port D I) (S : Finset I) :
    (pairs o S).total=Residue.pack o (Many.data S) := by
  ext a b
  simp only [Frame.total,Frame.part,Matrix.sum_apply,vecMulVec_apply,pairs,
    Pi.add_apply,Pi.sub_apply,spot,pack,Matrix.submatrix_apply,Pencil.twist,Matrix.of_apply]
  generalize o a=x
  generalize o b=y
  rcases x with x|⟨x,u⟩ <;> rcases y with y|⟨y,v⟩
  · simp
  · simp
  · simp
  by_cases mem : x∈S
  · let z : ↥S := ⟨x,mem⟩
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · by_cases eq : x=y
      · subst y;cases u <;> cases v <;> norm_num [Many.data,z,mem]
      · cases u <;> cases v <;> norm_num [Many.data,z,eq]
    · intro i _ ne
      have h : i.val≠x := fun e => ne (Subtype.ext e)
      simp [h]
  · rw [Finset.sum_eq_zero]
    · cases v <;> simp [Many.data,mem]
    · intro i _
      have h : i.val≠x := fun e => mem (e ▸ i.property)
      simp [h]

theorem actual_run [Fintype I] [Fintype D] [DecidableEq D]
    (o : Slot E ≃ Port D I) (S : Finset I) :
    DefectBill.change (Many.run o S)=(pairs o S).total :=
  (Many.change_eq o S).2.2.trans (pair_matrix o S).symm

end
end VerifierLift.Fraction
