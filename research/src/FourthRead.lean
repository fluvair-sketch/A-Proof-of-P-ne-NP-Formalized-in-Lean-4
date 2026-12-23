import FourthOrder
import FourthImage
import FourthToll

/-! All integer tests are on the same geometric boundary. The winding image and the existence of a prescribed nonzero extension detect precisely the original four-port defect. Both a full twist and a trefoil probe read the same bit. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open scoped ContinuousMap
def extensionAt (z : W) (s : Bool) (d : ℤ) := extendsOver (surface z s) d
def windingAt (z : W) (s : Bool) := windings (surface z s)
def oddSlot (z : W) := parity z true false false true=true
theorem pin_slot (x : W) : oddSlot (middle x) ↔ x∉SAT.language := by
  simp [oddSlot,unique,mark]
theorem all_degrees (x : W) (s : Bool) (d : ℤ) :
    (extensionAt (middle x) s d ↔ d=0 ∨ (x∉SAT.language ∧ s=true)) ∧
    (d∈windingAt (middle x) s ↔ extensionAt (middle x) s d) ∧
    (ordered (surface (middle x) s) d ↔ extensionAt (middle x) s d ∧ d%2=0) := by
  have t : extensionAt (middle x) s d ↔ d=0 ∨ (x∉SAT.language ∧ s=true) := by
    rw [extensionAt,shape,classification,mark,decide_eq_true_eq]
  exact ⟨t,(range _ _ _).trans t.symm,(actual_names _ _ _).trans (and_congr t.symm Iff.rfl)⟩
theorem nonzero (x : W) {d : ℤ} (g : d≠0) :
    ¬extensionAt (middle x) false d ∧
    (extensionAt (middle x) true d ↔ oddSlot (middle x)) := by
  rw [(all_degrees _ _ _).1,(all_degrees _ _ _).1,pin_slot]
  simp [g]
theorem opposed (x : W) :
    let z := middle x
    extensionAt z true 0 ∧
    (extensionAt z true 1 ↔ extensionAt z true 2) ∧
    (extensionAt z true 2 ↔ extensionAt z true 3) ∧
    (extensionAt z true 2 ↔ extensionAt z true (-2)) ∧
    (extensionAt z true 3 ↔ extensionAt z true (-3)) ∧
    (ordered (surface z true) 2 ↔ oddSlot z) ∧ ¬ordered (surface z true) 3 := by
  dsimp only
  refine ⟨(all_degrees _ _ _).1.mpr (.inl rfl),
    (nonzero _ (by decide)).2.trans (nonzero _ (by decide)).2.symm,
    (nonzero _ (by decide)).2.trans (nonzero _ (by decide)).2.symm,
    (nonzero _ (by decide)).2.trans (nonzero _ (by decide)).2.symm,
    (nonzero _ (by decide)).2.trans (nonzero _ (by decide)).2.symm,?_,?_⟩
  · rw [(all_degrees _ _ _).2.2,and_iff_left (by decide : (2:ℤ)%2=0)]
    exact (nonzero _ (by decide)).2
  intro h
  exact (by decide : (3:ℤ)%2≠0) (((all_degrees _ _ _).2.2.mp h).2)
theorem test_cost {d : ℤ} (g : d≠0) :
    (∃ B∈P, ∀ x, middle x∈B ↔ extensionAt (middle x) true d) ↔ P=NP := by
  rw [←obstruction]
  constructor
  · rintro ⟨B,h,p⟩
    refine ⟨Bᶜ,P_compl h,fun x => ?_⟩
    rw [Set.mem_compl_iff,p,(nonzero x g).2,pin_slot,fill];simp
  rintro ⟨B,h,p⟩
  refine ⟨Bᶜ,P_compl h,fun x => ?_⟩
  rw [Set.mem_compl_iff,p x,(nonzero x g).2,pin_slot,fill];simp
theorem exact_pair (x : W) :
    (windingAt (middle x) false={0}) ∧
    (windingAt (middle x) true=if x∈SAT.language then {0} else Set.univ) := by
  simp only [windingAt,image_group]
  by_cases g : x∈SAT.language <;> simp [g]

theorem cost_of_pin :
    (∃ R∈FP, ∀ x, x∈SAT.language →
      Scope.Arity.delivered (middle x) (gate (middle x)) (R (middle x))) ↔ P=NP := by
  constructor
  · rintro ⟨R,t,h⟩
    have a := mem_FP_comp first_fp gate_fp
    have r := mem_FP_pair (mem_FP_pair first_fp a) (mem_FP_comp first_fp t)
    have u : SAT.language ≤ₚ Scope.Arity.publicLanguage := by
      refine ⟨_,r,fun x => ?_⟩
      simp only [Scope.Arity.publicLanguage,Set.mem_ofPred_eq,Function.comp_apply,
        pairFst_pair,pairSnd_pair]
      refine ⟨h x,fun k => (challenge x).mp ?_⟩
      apply (BarrierRoundTrip.Positive.projection _ _).mp
      exact ⟨_,(Scope.Arity.public_answer (input x) _ _).mp k⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (u.mem_P Scope.Arity.public_P)
  intro eq
  obtain ⟨H,p,c⟩ := Scope.Arity.selected eq
  refine ⟨_,Scope.Arity.reply_fp p gate_fp,fun x k => ?_⟩
  exact (Scope.Arity.public_answer (input x) _ _).mpr
    ((Scope.Arity.truth (c (input x))).1 ((challenge x).mpr k)).1

end
end KnotRoundTrip.Next.Fourth
