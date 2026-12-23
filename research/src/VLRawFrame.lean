import VLFractionSlots

/-!
A local, unselected history. A column is a pair (table,query).
Everything in the history can be evaluated from this pair alone.
A choice of a successful column is used only to prove the rank and
the sharp upper bounds. It does not occur in the input tensors.
-/
namespace VerifierLift.Raw
noncomputable section
open scoped Classical
open PNP Replay Residue Fraction Matrix
open Inventory (Place incidence liveRows)
variable {E : ℕ} {I W D : Type} [Fintype I] [DecidableEq I]

abbrev Site (D I W : Type) := Port D (Place I W)

theorem eval (x : Vec E) (i : Slot E) : e i ⬝ᵥ x=x i ∧ x ⬝ᵥ e i=x i := by
  simp [dotProduct,e,ite_mul,mul_ite]

def row (o : Slot E ≃ Site D I W) (i : I) (b : Bool) : Slot E :=
  o.symm (.inr (.inl i,b))
def col (o : Slot E ≃ Site D I W) (i : I) (z : W) : Slot E :=
  o.symm (.inr (.inr (i,z),false))

def read (o : Slot E ≃ Site D I W) (V : I → W → Prop) (i : I) : Vec E :=
  fun a => Pencil.twist D (incidence V) (.inr (.inl i,false)) (o a)

omit [Fintype I] in
theorem int (o : Slot E ≃ Site D I W) (V : I → W → Prop) (i : I) : height 0 (read o V i) := by
  apply Fraction.unit
  intro a
  exact (Lattice.coeff_of_thin (Pencil.thin_twist (D:=D)
    (Inventory.tiny V) (.inr (.inl i,false)) (o a))).1

variable [Fintype W]

def frame (o : Slot E ≃ Site D I W) (V : I → W → Prop) (w : ↥(liveRows V) → W)
    (valid : ∀ i : ↥(liveRows V), V i.val (w i)) : Frame E (↥(liveRows V)) where
  w := fun i => e (row o i.val false)+e (row o i.val true)
  v := fun i => e (col o i.val (w i))
  l := fun i => e (row o i.val false)
  h := fun i => read o V i.val
  w0 := fun _ => (integer _).add (integer _)
  v0 := fun _ => integer _
  l0 := fun _ => integer _
  h0 := fun _ => int _ _ _
  lw := by
    intro i j
    simp [dotProduct_add,Fraction.dot,row,o.symm.injective.eq_iff]
  hv := by
    intro i j
    rw [(eval _ _).2]
    by_cases eq : i=j
    · subst j;simp [read,col,Pencil.twist,incidence,valid]
    · have ne : i.val≠j.val := fun e => eq (Subtype.ext e)
      simp [read,col,Pencil.twist,incidence,ne,eq]
  lv := by
    intro i j
    simp [Fraction.dot,row,col,o.symm.injective.eq_iff]
  hw := by
    intro i j
    rw [dotProduct_add,(eval _ _).2,(eval _ _).2]
    simp [read,row,Pencil.twist,incidence]

variable {V : I → W → Prop} {w : ↥(liveRows V) → W}

theorem bound (o : Slot E ≃ Site D I W) (h : ∀ i : ↥(liveRows V), V i.val (w i)) :
    (frame o V w h).bounded := by
  intro i j a b
  have le : |read o V j.val b| ≤ 1 := by
    have r := (Lattice.coeff_of_thin (Pencil.thin_twist (D:=D) (Inventory.tiny V)
      (.inr (.inl j.val,false)) (o b))).2
    rw [Nat.cast_one] at r
    exact r
  change |(e (row o i.val false) a+e (row o i.val true) a)*read o V j.val b|≤1
  have ne : row o i.val false≠row o i.val true := by simp [row]
  by_cases l : row o i.val false=a
  · subst a;simpa [Fraction.e,Ne.symm ne] using le
  by_cases r : row o i.val true=a
  · simpa [Fraction.e,l,r] using le
  · simp [Fraction.e,l,r]

omit [Fintype I] [Fintype W] in
theorem located (o : Slot E ≃ Site D I W) (i : I) (b : Bool) (a : Slot E) :
    e (row o i b) a = if Sum.inr (Sum.inl i,b)=o a then 1 else 0 := by
  simp only [Fraction.e,row,Equiv.symm_apply_eq]

theorem complete (o : Slot E ≃ Site D I W) (h : ∀ i : ↥(liveRows V), V i.val (w i)) :
    (frame o V w h).total=pack o (incidence V) := by
  ext a b
  simp only [Frame.total,Frame.part,frame,Matrix.sum_apply,vecMulVec_apply,
    Pi.add_apply,located,pack,Matrix.submatrix_apply]
  generalize o a=z
  rcases z with z|⟨(i|⟨i,u⟩),c⟩
  · simp [Pencil.twist]
  · by_cases p : i∈liveRows V
    · let k : ↥(liveRows V) := ⟨i,p⟩
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · unfold read
        generalize o b=y
        rcases y with _|⟨_,_⟩ <;> cases c <;> simp [k,Pencil.twist]
      · intro j _ bad
        have ne : j.val≠i := fun e => bad (Subtype.ext e)
        simp [ne]
    · have none (x : W) : ¬V i x := fun e =>
        p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,e⟩)
      rw [Finset.sum_eq_zero]
      · generalize o b=y
        rcases y with y|⟨(j|⟨j,v⟩),d⟩ <;> simp [Pencil.twist,incidence,none]
      · intro j _
        have ne : j.val≠i := fun e => p (e ▸ j.property)
        simp [ne]
  · generalize o b=y
    rcases y with y|⟨(j|⟨j,v⟩),d⟩ <;> simp [Pencil.twist,incidence]

theorem realize (o : Slot E ≃ Site D I W) (V : I → W → Prop) :
    ∃ F : Frame E (↥(liveRows V)), F.total=pack o (incidence V) ∧ F.bounded := by
  choose w hw using fun i : ↥(liveRows V) => (Finset.mem_filter.mp i.property).2
  exact ⟨frame o V w hw,complete _ hw,bound _ hw⟩

end
end VerifierLift.Raw
