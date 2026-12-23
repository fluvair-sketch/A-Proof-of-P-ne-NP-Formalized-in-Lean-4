import FWLoopCase

/-! Keep both old parities equal. For a coordinate allocation at half
    opening every other proper intermediate cut can be changed by a
    two-position mask, invisible to one paid side. -/
namespace FinalWeave.Loop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open WeftOutside (outside fits fork common)
open scoped Classical
noncomputable section
variable {p z c : Bits} {F H R : Bits → Bits} {t E n q : ℕ} {T D : Finset Bits} {A : List Bits}

open Mask (pin)
open StopParity (part)
variable {u : ℕ} {s : Supply} {a i j : Slot (3*u)} {U V : Finset (Slot (3*u))}

theorem pair (a : Slot (3*u)) (w : Joint s u) (bill : StopCross.meets w U)
    (_key : a∈U) (r : Run (3*u)) (alloc : w=Allocate.allocate s r Uᶜ)
    (inside : i∈V) (out : j∉V) (first : a∈V) (other : i≠a) (side : i∈U ↔ j∈U) :
    let x := pin i+pin j
    silentAt w.toBook a x 0 i ∧ part U x=part U 0 ∧ part V x≠part V 0 := by
  intro x
  have ij : i≠j := fun h => out (h ▸ inside)
  have zero (S : Finset (Slot (3*u))) (l : i∈S) (h : j∈S) :
      ∀ k, k∉S → x k=0 := by
    intro k hk
    have e : k≠i := fun eq => hk (eq.symm ▸ l)
    have f : k≠j := fun eq => hk (eq.symm ▸ h)
    simp [x,pin,e,f]
  have col : Weft.collision w.toBook x 0 := by
    subst w
    unfold Weft.collision
    rw [map_zero,map_zero]
    by_cases hit : i∈U
    · exact .inr (Allocate.invisible s r U x (zero U hit (side.mp hit)))
    exact .inl (Allocate.invisible s r Uᶜ x (zero _ (Finset.mem_compl.mpr hit)
      (Finset.mem_compl.mpr (mt side.mpr hit))))
  have even : Mask.label x=false := StopParity.pair_even i j
  have raw : Mask.mass x=0 := by simpa [Mask.label] using even
  have nil : Mask.mass (0 : Vec (3*u))=0 := by simp [Mask.mass]
  have off : a≠j := fun e => out (e ▸ first)
  have same : x a=(0 : Vec (3*u)) a := by simp [x,pin,other.symm,off]
  have diff : x i≠(0 : Vec (3*u)) i := by simp [x,pin,ij]
  have empty : Mask.label (0 : Vec (3*u))=false := by simp [Mask.label,nil]
  refine ⟨make raw nil col same diff,col.elim (bill.2.2.1 _ _ even empty)
    (bill.2.2.2 _ _ even empty),?_⟩
  simp [x,part,pin,Finset.sum_add_distrib,inside,out]

theorem interior (a : Slot (3*u)) (w : Joint s u) (bill : StopCross.meets w U)
    (key : a∈U) (r : Run (3*u)) (alloc : w=Allocate.allocate s r Uᶜ)
    (first : a∈V) (many : 1<V.card) (proper : V⊂Finset.univ)
    (nested : V⊂U ∨ U⊂V) :
    ∃ i∈V, ∃ j∉V,
      let x := pin i+pin j
      silentAt w.toBook a x 0 i ∧ part U x=part U 0 ∧ part V x≠part V 0 := by
  rcases nested with less|more
  · have ss : ({a} : Finset _) ⊂ V := by
      refine ⟨Finset.singleton_subset_iff.mpr first,fun h => ?_⟩
      exact many.not_ge ((Finset.card_le_card h).trans_eq (Finset.card_singleton _))
    obtain ⟨i,vi,oi⟩ := Finset.exists_of_ssubset ss
    obtain ⟨j,uj,vj⟩ := Finset.exists_of_ssubset less
    exact ⟨i,vi,j,vj,pair a w bill key r alloc vi vj first
      (fun e => oi (Finset.mem_singleton.mpr e)) (iff_of_true (less.1 vi) uj)⟩
  obtain ⟨i,vi,ui⟩ := Finset.exists_of_ssubset more
  obtain ⟨j,_,vj⟩ := Finset.exists_of_ssubset proper
  exact ⟨i,vi,j,vj,pair a w bill key r alloc vi vj first
    (fun e => ui (e.symm ▸ key)) (iff_of_false ui (fun m => vj (more.1 m)))⟩

variable {m : Cube.Machines} {pr : Process m} {l k : ℕ} {M : TM k}
  {board : Port.Board (3*u)}

theorem every_other (rec : Record pr M l board) (τ : ℕ)
    (eq : U=Press.opened rec τ) (key : rec.last∈U)
    (w : Joint s u) (bill : StopCross.meets w U)
    (r : Run (3*u)) (alloc : w=Allocate.allocate s r Uᶜ)
    (t : ℕ) (here : V=Press.opened rec t) (many : 1<V.card)
    (proper : V.card<2^(3*u)) (diff : V≠U) :
    ∃ i∈V, ∃ j∉V,
      let x := pin i+pin j
      silentAt w.toBook rec.last x 0 i ∧ part U x=part U 0 ∧ part V x≠part V 0 := by
  subst V U
  have first := Press.Shared.contains_last rec (t:=t) (Finset.card_pos.mp (by omega))
  have notAll : Press.opened rec t ⊂ Finset.univ :=
    ⟨Finset.subset_univ _,by
      intro h
      have le := Finset.card_le_card h
      rw [Finset.card_univ,Fintype.card_fin] at le
      omega⟩
  have mono (x y : ℕ) (h : x≤y) : Press.opened rec y ⊆ Press.opened rec x :=
    fun k hk => (Press.time_iff rec x k).mpr (h.trans ((Press.time_iff rec y k).mp hk))
  apply interior rec.last w bill key r alloc first many notAll
  rcases le_total τ t with less|more
  · exact .inl ⟨mono _ _ less,fun rev => diff (Finset.Subset.antisymm (mono _ _ less) rev)⟩
  exact .inr ⟨mono _ _ more,fun rev => diff (Finset.Subset.antisymm rev (mono _ _ more))⟩

end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.pair
#print axioms FinalWeave.Loop.interior
#print axioms FinalWeave.Loop.every_other
