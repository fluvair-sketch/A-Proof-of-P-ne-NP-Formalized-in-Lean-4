import FWAfterFibre

/-! Use one common translation on a set of at least half the vectors.
The three marks and one fixed paid side remain constant on its image. -/
namespace FinalWeave.AfterFibre
open PNP.Replay (Book Slot Accurate)
open Paid (Vec signal)
open Mask (F mass)
open StopParity (part)
open MergeLimit (supp)
open scoped Classical
noncomputable section
variable {E q : ℕ}

private theorem reflected (v : Vec E) :
    supp (v + (fun _ => 1)) = (supp v)ᶜ := by
  ext i
  simp only [supp,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply]
  exact (by decide : ∀ z : F, z+1 ≠ 0 ↔ ¬(z ≠ 0)) _

private theorem choose_side (pos : 0<E) (S : Finset (Vec E)) :
    ∃ D ⊆ S, S.card ≤ 2*D.card ∧ ∃ c : Vec E,
      mass c=0 ∧ ∀ v∈D, (supp (v+c)).card ≤ 2^E/2 := by
  let small (v : Vec E) := (supp v).card ≤ 2^E/2
  have total := Finset.card_filter_add_card_filter_not (s:=S) small
  by_cases enough : S.card ≤ 2*(S.filter small).card
  · refine ⟨_,Finset.filter_subset small S,enough,0,by simp [mass],fun v h => ?_⟩
    rw [add_zero]
    exact (Finset.mem_filter.mp h).2
  refine ⟨_,Finset.filter_subset (fun v => ¬small v) S,by omega,
    fun _ => 1,?_,fun v h => ?_⟩
  · have h : mass (fun _ : Slot E => 1) = ((2^E : ℕ) : F) := by
      simp [mass,Slot]
    rw [h,Nat.cast_pow,show ((2:ℕ):F)=0 by decide,zero_pow pos.ne']
  · have high : ¬(supp v).card ≤ 2^E/2 := (Finset.mem_filter.mp h).2
    have cap := Finset.card_le_univ (supp v)
    rw [Fintype.card_fin] at cap
    rw [reflected,Finset.card_compl,Fintype.card_fin]
    omega

private theorem shift_read {Y : Type} [AddCommGroup Y] (A : Vec E →+ Y)
    (D : Finset (Vec E)) (c : Vec E) (zero : ∀ x∈D, A x=0) :
    ∀ x∈D.image (·+c), ∀ y∈D.image (·+c), A x=A y := by
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  rw [map_add,map_add,zero u hu,zero v hv]

theorem half (w : Book E) (a : Slot E) (U : Finset (Slot E))
    (pos : 0<E) (bits : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E) :
    ∃ S : Finset (Paid.Vec E), 2^(2^E/2-3) ≤ 2*S.card ∧
      (∀ v∈S, MergeLimit.half v) ∧
      (∀ x∈S, ∀ y∈S, x a=y a ∧ StopParity.part U x=StopParity.part U y) ∧
      ((∀ x∈S, ∀ y∈S, Paid.signal w.first x=Paid.signal w.first y) ∨
       (∀ x∈S, ∀ y∈S, Paid.signal w.second x=Paid.signal w.second y)) := by
  obtain ⟨S,enough,mark,side0⟩ := large w a U pos bits ok cheap
  obtain ⟨D,sub,size,c,even,low⟩ := choose_side pos S
  have addMass (x : Vec E) : mass (x+c) = mass x + mass c := by
    simp only [mass,Pi.add_apply,Finset.sum_add_distrib]
  have addPart (x : Vec E) : part U (x+c) = part U x + part U c := by
    simp only [part,Pi.add_apply,Finset.sum_add_distrib]
  refine ⟨D.image (·+c),?_,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    exact enough.trans size
  · intro x h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact ⟨by rw [addMass,(mark v (sub hv)).1,even,zero_add],low v hv⟩
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,va,vp⟩ := mark v (sub hv)
    obtain ⟨_,ua,up⟩ := mark u (sub hu)
    rw [Pi.add_apply,Pi.add_apply,addPart,addPart,va,ua,vp,up]
    exact ⟨rfl,rfl⟩
  exact side0.imp (fun h => shift_read _ D c (fun v hv => h v (sub hv)))
    (fun h => shift_read _ D c (fun v hv => h v (sub hv)))

end
end FinalWeave.AfterFibre
#print axioms FinalWeave.AfterFibre.half
