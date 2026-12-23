import RingPrograms
import DefectCore

/-!
Use the original 20 sites and their exact occupancy theorem.
A physical defect moving to site i and a coordinate change moving
the submitted answer with it have different intersections.
-/
namespace Elevator.Circuit.Twenty
open Complexity DefectTensor
open scoped Classical
noncomputable section

def rename (i : Site) := Equiv.swap i tip
def openAt (H : Prop) (i p : Site) := rename i p∈tags H true
def survive (H : Prop) (I : Finset Site) :=
  Finset.univ.filter fun p => ∀ i∈I, openAt H i p
def tracked (H : Prop) := Finset.univ.filter fun p => ∀ i, openAt H i (rename i p)
def avoid (i : Site) : Site := (i.1,!i.2)

theorem twenty : Fintype.card Site=20 := by simp [Site]
theorem marked (H : Prop) (i p : Site) :
    openAt H i p ↔ p≠i ∨ H := by
  have e : rename i p=tip ↔ p=i := by
    have tipAt : rename i i=tip := Equiv.swap_apply_left _ _
    exact ⟨fun t => (rename i).injective (t.trans tipAt.symm),fun t => t.symm ▸ tipAt⟩
  rw [openAt,DefectTensor.exactly,e]
  tauto

theorem count (H : Prop) (I : Finset Site) :
    (survive H I).card = if H then 20 else 20-I.card := by
  by_cases h : H
  · have all : survive H I=Finset.univ := by ext a;simp [survive,marked,h]
    rw [all,Finset.card_univ,twenty,ite_eq_left h]
  · have all : survive H I=Finset.univ \ I := by
      ext a
      simp only [survive,Finset.mem_filter,Finset.mem_univ,true_and,marked,
        h,or_false,Finset.mem_sdiff]
      exact ⟨fun t u => t _ u rfl,fun t i q e => t (e.symm ▸ q)⟩
    rw [all,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,twenty,ite_eq_right h]

theorem transport (H : Prop) :
    tracked H = tags H true := by
  ext p
  have law (i : Site) : rename i (rename i p)=p := Equiv.swap_apply_self _ _ _
  constructor
  · intro s
    have h : ∀ i, openAt H i (rename i p) := (Finset.mem_filter.mp s).2
    have e := h tip
    rw [openAt,law] at e
    exact e
  · intro s
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
    rw [openAt,law];exact s

theorem split :
    (survive False Finset.univ).card=0 ∧ (tracked False).card=19 ∧
    (∀ i, openAt False i (avoid i)) ∧ ∀ p, ∃! i, ¬openAt False i p := by
  refine ⟨by rw [count,Finset.card_univ,twenty];simp,
    by rw [transport,(DefectTensor.counts False).2];simp,?_,?_⟩
  · intro i
    apply (marked _ _ _).mpr
    exact Or.inl fun e => (by decide : ∀ b : Bool, (!b)≠b) i.2 (congrArg Prod.snd e)
  · intro p
    simp only [marked,or_false,not_ne_iff]
    exact ⟨p,rfl,fun _ a => a.symm⟩

theorem one_challenge (H : Prop) :
    (∀ p, ∃ i, ¬openAt H i p) ↔ ¬H := by
  constructor
  · rintro all h
    obtain ⟨i,no⟩ := all tip
    exact no ((marked _ _ _).mpr (.inr h))
  · exact fun h p => ⟨p,fun hit => ((marked _ _ _).mp hit).elim (· rfl) h⟩

/-- All 20 sites can be challenged by the SAME word v, at the same
outer address. Which row hits a particular output p is always p. -/
def covered (y a : W) :=
  ∃ v : W, v.length≤y.length+1 ∧ ∀ p, ∃! i, ¬openAt (pass y a v) i p

theorem bounded_failure (y a : W) :
    ¬completeAt y a ↔ ∃ v : W, v.length≤y.length+1 ∧ ¬pass y a v := by
  constructor
  · intro no
    by_cases s : BarrierRoundTrip.Static.valid y a
    · obtain ⟨v,p,h⟩ := not_not.mp (mt (at_address s).1.mpr no) true
      obtain ⟨_,_,w,_⟩ := (show path y a v from p)
      exact ⟨v,(SAT.ThreeSAT.witness_length_le (pairFst y) _ w).trans
        (Nat.succ_le_succ (pairFst_length_le y)),(reject s _).mpr ⟨p,h⟩⟩
    · exact ⟨[],Nat.zero_le _,fun e => s e.1⟩
  · rintro ⟨v,_,no⟩ h
    exact no ((uniform_test _ _).mp h v)

theorem coverage (y a : W) : covered y a ↔ ¬completeAt y a := by
  rw [covered,bounded_failure]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  refine ⟨fun h => (one_challenge _).mp (fun p => (h p).exists),?_⟩
  intro no p
  simp only [marked,no,or_false,not_ne_iff]
  exact ⟨p,rfl,fun _ a => a.symm⟩

theorem quantifier_swap (y a : W) :
    (∀ p, ∃ v : W, v.length≤y.length+1 ∧ ∃ i, ¬openAt (pass y a v) i p) ↔ covered y a := by
  constructor
  · intro h
    obtain ⟨v,k,i,no⟩ := h tip
    exact (coverage _ _).mpr ((bounded_failure _ _).mpr
      ⟨v,k,fun p => no ((marked _ _ _).mpr (.inr p))⟩)
  · rintro ⟨v,k,all⟩ p;exact ⟨_,k,(all p).exists⟩

theorem algorithm_first :
    (∀ f∈FP, ∀ select : W → Site, ∃ y∈closed, ∃ v : W, v.length≤y.length+1 ∧
      ∃ i, ¬openAt (pass y (f y) v) i (select y)) ↔ P≠NP := by
  constructor
  · intro attack eq
    obtain ⟨f,p,h⟩ := conditional.mpr eq
    obtain ⟨y,m,v,_,i,bad⟩ := attack f p (fun _ => tip)
    exact bad ((marked _ _ _).mpr (.inr ((uniform_test _ _).mp (h y m) v)))
  · intro ne f fp select
    have e : ∃ y∈closed, ¬completeAt y (f y) := by
      by_contra! all
      exact ne (conditional.mp ⟨_,fp,all⟩)
    obtain ⟨y,m,h⟩ := e
    obtain ⟨v,k,p⟩ := (quantifier_swap y (f y)).mpr ((coverage _ _).mpr h) (select y)
    exact ⟨y,m,v,k,p⟩

end
end Elevator.Circuit.Twenty
#print axioms Elevator.Circuit.Twenty.split
#print axioms Elevator.Circuit.Twenty.quantifier_swap
#print axioms Elevator.Circuit.Twenty.algorithm_first
