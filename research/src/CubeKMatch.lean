import CubeKPorts
import OwnCubePublic

/-! Same code, same row, same pivot, same fold. The elevator's ordinary
public matrix and the canonical gate compute the same twelve-bit value.
The native pass table has the opposite pivot bit. -/
namespace KnotRoundTrip.Next.Saturation.Drop.Ports
open Complexity Weave.OddCube BarrierRoundTrip
open FinalWeave.Kernel Feedback.Native CoastlineQ.Own.Port PNP.Replay
open scoped Classical
noncomputable section
variable {E : ℕ} (b : Board E) (e : Corner ↪ Slot E)
variable {q : Polynomial ℕ} {c p y : W} {R : W → W}

abbrev outside (q : Polynomial ℕ) (p c : W) :=
  CoastlineQ.Own.Cube.Public.matrix pivot q p c

theorem axis (t : Bool) : standard t = overlay (pass id)
    (if t then pulse (pivot,pivot) else fun _ _ => false) := by
  funext i j
  by_cases d : i=pivot
  · subst i
    by_cases k : j=pivot
    · subst j;cases t <;> rfl
    cases t <;> simp [standard,overlay,pass,pulse,k,Ne.symm k,bitXor]
  by_cases same : i=j
  · subst j
    cases t <;> simp [standard,overlay,pass,pulse,d,bitXor]
  cases t <;> simp [standard,overlay,pass,pulse,d,beq_eq_false_iff_ne.mpr d,bitXor,
    same,bne_iff_ne.mpr same]

theorem public_form (h : Contract q) (p c : W) :
    outside q p c=standard (decide (¬Crossing.Full p c)) := by
  rw [outside,CoastlineQ.Own.Cube.Public.form pivot h,axis]
  by_cases e : ¬Crossing.Full p c
  · rw [ite_eq_left (show CoastlineQ.Own.Cube.Public.hole p c from e),
      decide_eq_true e,ite_eq_left rfl]
  rw [ite_eq_right (show ¬ CoastlineQ.Own.Cube.Public.hole p c from e),
    decide_eq_false e,ite_eq_right Bool.false_ne_true]
  funext i j
  simp [overlay,bitXor]

theorem same_value (h : Contract q) (p c : W) :
    output (outside q p c) = output (folded q p c) := by
  rw [public_form h,cellwise h]
  cases decide (¬Crossing.Full p c)
  · exact original_words.1.trans words.1.symm
  exact original_words.2.trans words.2.symm

theorem flip (t : Bool) : standard (!t) = overlay (standard t) (pulse (pivot,pivot)) := by
  funext i j
  by_cases v : j=pivot
  · subst j
    by_cases u : i=pivot
    · subst i
      cases t <;> rfl
    simp [standard,overlay,pulse,u,beq_eq_false_iff_ne.mpr u,bitXor]
  have no (a : Bool) : standard a i j = decide (i≠j) := by
    by_cases w : i=j
    · subst i; simp [standard,v]
    simp [standard,w]
  simp [overlay,pulse,no,v,bitXor]

theorem pivot_law (h : Contract q) (a : Crossing.contest R)
    (left : anchored b e c) (right : separate b e (defend R b.page c)) :
    let y := defend R b.page c
    let G := native b e c y
    let H := outside q b.page c
    H = overlay G (pulse (pivot,pivot)) ∧
      H pivot pivot= !(G pivot pivot) ∧
      (∀ i j, (i,j)≠(pivot,pivot) → H i j=G i j) ∧
      output H = output (folded q b.page c) ∧
      (output G ^^^ output H)=0xd92 := by
  let y := defend R b.page c
  have w : demand b.page c y ↔ Crossing.Full b.page c := Crossing.actual_row a
  have comp : decide (¬ Crossing.Full b.page c)= !(decide (demand b.page c y)) := by
    by_cases yes : demand b.page c y
    · rw [decide_eq_true yes,decide_eq_false (not_not.mpr (w.mp yes))];rfl
    rw [decide_eq_false yes,decide_eq_true (mt w.mpr yes)];rfl
  have delta : outside q b.page c = overlay (native b e c y) (pulse (pivot,pivot)) := by
    rw [public_form h,comp,actual b e left right,flip]
  refine ⟨delta,?_,?_,same_value h _ _,?_⟩
  · rw [delta];simp [overlay,pulse,bitXor,y]
  · intro i j ne
    rw [delta,overlay,pulse]
    by_cases v : j=pivot
    · have t : i≠pivot := fun e => ne (Prod.ext e v)
      simp [v,beq_eq_false_iff_ne.mpr t,bitXor,y]
    simp [v,bitXor,y]
  rw [same_value h,project_row h a]
  exact (contrast b e left right).2.2

end
end KnotRoundTrip.Next.Saturation.Drop.Ports

