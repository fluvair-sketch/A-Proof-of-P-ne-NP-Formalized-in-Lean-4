import FWUniform
import OwnCubePressControl

/-! Controlled replay using the very same public gate on all the cells.
    The raw answers, historical table and both K15 panels have the original
    values. This identifies answers, not physical traces of different machines. -/
namespace FinalWeave.Retest
open Complexity BarrierRoundTrip
open PNP.Replay
open CoastlineQ.Own.Cube.OriginCut.Pairs (Input)
open CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary (code)
open Stars (W)
open scoped Classical
noncomputable section
variable {E q : ℕ} {g : W → W}

abbrev Point := Weave.OddCube.Corner
def ask (e : Input E ≃ Slot E) (S : Finset (Slot E)) (i j : Slot E) :=
  Angle.refuse Uniform.reader (e.symm i) (e.symm (if i∈S then i else j))
def table (e : Input E ≃ Slot E) (S : Finset (Slot E)) : Square E :=
  Matrix.of fun i j => if ask e S i j = false then 1 else 0
def face (e : Input E ≃ Slot E) (S : Finset (Slot E))
    (a : Point ↪ Slot E) : Kernel.Panel :=
  fun i j => decide (∃ t, ask e S (a i) (a t)=false ∧ t≠j)

theorem cell (e : Input E ≃ Slot E) (S : Finset (Slot E)) (i j : Slot E) :
    ask e S i j=false ↔ CoastlineQ.Own.Cube.OriginCut.Press.Plain.ok S i j := by
  rw [ask,Uniform.equality,e.symm.injective.eq_iff,
    CoastlineQ.Own.Cube.OriginCut.Press.Plain.cell]
  by_cases h : i∈S <;> simp [h]

theorem replay (e : Input E ≃ Slot E) (S : Finset (Slot E)) (a : Point ↪ Slot E) :
    table e S=CoastlineQ.Own.Cube.OriginCut.Press.Plain.raw S ∧
    face e S a=CoastlineQ.Own.Cube.OriginCut.Press.Plain.panel S a := by
  constructor
  · ext i j
    simp only [table,CoastlineQ.Own.Cube.OriginCut.Press.Plain.raw,
      Matrix.of_apply,cell]
  funext i j
  simp only [face,CoastlineQ.Own.Cube.OriginCut.Press.Plain.panel,cell]

/-- The entry that changed is an existential comparison, not a
    refusal of the original active zero-address ticket. -/
theorem pivotal (e : Input E ≃ Slot E) (a : Point ↪ Slot E) (k : Point) :
    face e ∅ a k k=false ∧ face e {a k} a k k=true ∧
    ask e ∅ (a k) (a k)=false ∧ ask e {a k} (a k) (a k)=false ∧
    ∀ j, j≠k → ask e ∅ (a k) (a j)=true ∧ ask e {a k} (a k) (a j)=false := by
  have t (S : Finset (Slot E)) (i j : Point) :
      face e S a i j=true ↔ i≠j ∨ a i∈S := by
    rw [(replay e S a).2,CoastlineQ.Own.Cube.OriginCut.Press.Plain.panel_eq]
  have p (S : Finset (Slot E)) (i j : Point) :
      ask e S (a i) (a j)=false ↔ a i∈S ∨ i=j := by
    rw [cell,CoastlineQ.Own.Cube.OriginCut.Press.Plain.cell,a.injective.eq_iff]
  refine ⟨Bool.eq_false_iff.mpr (by simp [t]),by simp [t],by simp [p],by simp [p],?_⟩
  intro j diff
  exact ⟨Bool.eq_true_of_not_eq_false (by simp [p,Ne.symm diff]),by simp [p]⟩

theorem single_program (built : ∀ x, Thread.Built x (g x)) (pos : 3≤E)
    (e : Input E ≃ Slot E) (a : Point ↪ Slot E) (k : Point) :
    Thread.Public Uniform.reader ∧ (∀ x, Plain.sound x (g x) (Uniform.reader x)) ∧
    (∀ i j : Input E, Plain.price (code i j) (g (code i j)) (Uniform.reader (code i j))=1) ∧
    face e {a k} a=Kernel.overlay (face e ∅ a) (Kernel.pulse (k,k)) ∧
    SecondExchange.total K15Code.f (face e ∅ a)=1 ∧
    SecondExchange.total K15Code.f (face e {a k} a)≠1 ∧
    ∀ q, 4*E≤q → ∃ u : Book E,
      (u.run.Zhat-u.run.F)=table e {a k} ∧ Accurate u q ∧ u.total q=q*2^E ∧
      (∀ v : Book E, Accurate v q → u.total q≤v.total q) ∧
      ∀ b, b<E → ∀ tag : Input E → Input b, ¬Mask.preserves u tag e Uniform.reader := by
  obtain ⟨_,_,pulse,old,new,prices⟩ :=
    CoastlineQ.Own.Cube.OriginCut.Press.Plain.counter a k (by omega)
  rw [(replay e {a k} a).2,(replay e ∅ a).2]
  refine ⟨Uniform.public_reader,Uniform.reliable built,Uniform.all_scales built,
    pulse,old,new,fun q l => ?_⟩
  obtain ⟨u,run,ok,pay⟩ := (prices q l).2.1.1
  refine ⟨u,?_,ok,pay,fun v h => pay.trans_le (total_lower v (by omega) l h),?_⟩
  · rw [run,(replay e {a k} a).1]
    change (∑ _ : Fin 1, CoastlineQ.Own.Cube.OriginCut.Press.Plain.raw {a k}) -
      (∑ i : Fin 0, (i.elim0 : Square E)) = _
    rw [Fin.sum_univ_one, Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  intro b small tag keep
  obtain ⟨x,z,v,c,h⟩ := Uniform.no_transfer pos small tag e u l ok pay.le
  exact zero_ne_one ((keep x z c.1 v c.2.1 c.2.2.1).symm.trans h)

end
end FinalWeave.Retest
#print axioms FinalWeave.Retest.replay
#print axioms FinalWeave.Retest.pivotal
#print axioms FinalWeave.Retest.single_program
