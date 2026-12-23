import FWSourcePanel
import FWSourceEscape

/-! Compare the last code on the same finite input family as the grid.
    The old outputs are pairwise distinct; the new one differs from all
    of them. Make the choice of off-grid input address explicit. -/
namespace FinalWeave.SourceView
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open Feedback.Native (defend demand)
open SquareMask (Idx probe)
open Pairs (Input)
open scoped Classical
noncomputable section
variable {E h b a n l : ℕ} {m : Cube.Machines} {q : Process m} {p : Bits}
    {B : Port.Board E} {T : Finset Bits}

def pushed (r : Record q m.A l B) (answer : Bits → Bits)
    (h b : ℕ) (code : Idx E → Bits) (last : Bits) :=
  ∃ (times : Fin h → ℕ) (loc : Bits → Idx E) (tag : Bits → Input b)
    (read : Input h → Input b → Bits),
    let hist := fun c k => probe r (SquareMask.index E (loc c)) (times k)
    (∀ i, loc (code i)=i) ∧
    (∀ i, read (hist (code i)) (tag (code i))=answer (code i)) ∧
    hist last=(fun _ => true) ∧ hist last ≠ (fun _ => false) ∧
    read (hist last) (tag last)=answer last

/-- Extend a partial information scheme to actual words. It is a
    scale-specific lookup, without efficiency or gate claims. -/
theorem extend_words {code : Idx E → Bits} {last : Bits} {answer : Bits → Bits}
    (r : Record q m.A l B) (distinct : Function.Injective (answer ∘ code))
    (outside : ∀ i, answer last≠answer (code i)) (few : a≤E) (many : 2≤a) :
    pushed r answer (2^a-1) (2*E-a) code last := by
  have inj : Function.Injective code := fun i j h => distinct (congrArg answer h)
  have off (i) : code i ≠ last := fun eq => outside i (congrArg answer eq.symm)
  obtain ⟨times,hist,tag,read,z,v,law,old,ones,nz,extra⟩ :=
    nonzero r few many (answer ∘ code) (answer last)
  let loc := fun c => if c=last then z else Function.extend code id (fun _ => z) c
  let flags := fun c => if c=last then v else Function.extend code tag (fun _ => v) c
  have back (i) : loc (code i)=i := by
    rw [show loc (code i)=Function.extend code id (fun _ => z) (code i) from ite_eq_right (off i),
      inj.extend_apply];rfl
  have keep (i) : flags (code i)=tag i := by
    rw [show flags (code i)=Function.extend code tag (fun _ => v) (code i) from ite_eq_right (off i),
      inj.extend_apply]
  let run := fun c k => probe r (SquareMask.index E (loc c)) (times k)
  have via (c) : run c=hist (loc c) := funext fun k => (law _ _).symm
  have atLast : run last=hist z := (via last).trans (congrArg hist (show loc last=z from ite_eq_left rfl))
  refine ⟨times,loc,flags,read,back,?_,atLast.trans ones,fun h => nz (atLast.symm.trans h),?_⟩
  · intro i
    change read (run (code i)) (flags (code i))=_
    rw [via,back,keep]
    exact old i
  change read (run last) (flags last)=_
  rw [atLast,show flags last=v from ite_eq_left rfl]
  exact extra

def actualTarget (q : Process m) (p : Bits) (i : Idx E) :=
  defend m.R.fn p (SourcePanel.code q p i)

def no_zero (r : Record q m.A l B) (q : Process m) (p : Bits) (n a : ℕ) :=
  let h := 2^a-1
  let b := 2*E-a
  ∀ (ask : ∀ k : Fin h, Input k.val → ℕ) (hist : Idx E → Input h),
    (∀ x k, hist x k = probe r (SquareMask.index E x)
      (ask k (fun u => hist x (Fin.castLE k.isLt.le u)))) →
    ∀ (tag : Idx E → Input b) (read : Input h → Input b → Bits),
      (∀ i, read (hist i) (tag i)=actualTarget q p i) →
      ∀ v, read (fun _ => false) v ≠ defend m.R.fn p (SourcePanel.lastCode q p n)

variable (panel : SourcePanel.Real q p n T E)
include panel

theorem target_inj : Function.Injective (actualTarget (E:=E) q p) := by
  have eq : actualTarget (E:=E) q p=SourcePanel.row q p := funext panel.reported
  rw [eq]
  exact panel.distinct

theorem fresh (i : Idx E) :
    defend m.R.fn p (SourcePanel.lastCode q p n)≠actualTarget q p i :=
  fun eq => panel.different m.R.fn m.check i (eq.trans (panel.reported i))

theorem boundary (r : Record q m.A l B) (few : a≤E) (many : 2≤a) :
    no_zero r q p n a ∧
    pushed r (defend m.R.fn p) (2^a-1) (2*E-a)
      (SourcePanel.code q p) (SourcePanel.lastCode q p n) := by
  constructor
  · intro ask hist law tag read good v
    have eq : (2^E)^2=(2^a-1+1)*2^(2*E-a) := by
      rw [Nat.sub_add_cancel (Nat.two_pow_pos _),←pow_mul,←pow_add,
        show a+(2*E-a)=E*2 by omega]
    exact SourcePanel.separated panel r ask hist law eq tag read good v
  exact extend_words r (target_inj panel) (fresh panel) few many

end
end FinalWeave.SourceView
#print axioms FinalWeave.SourceView.extend_words
#print axioms FinalWeave.SourceView.target_inj
#print axioms FinalWeave.SourceView.fresh
#print axioms FinalWeave.SourceView.boundary
