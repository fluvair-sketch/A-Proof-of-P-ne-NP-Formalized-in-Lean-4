import FWMask
import FWLocalGate

/-! Determine the missing signal before the gate is fixed.  The concrete
    obligation is a single bit at an active port.  The masks are algebraic
    tests; no restriction on what an ordinary gate can see is presumed. -/
namespace FinalWeave.Mask
open FinalWeave.Angle FinalWeave.Paid
open PNP.Replay
open CoastlineQ.Own.Cube.OriginCut hiding charge
open CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary (code)
open BarrierRoundTrip
open Pairs (Input)
open scoped Classical
noncomputable section
variable {E q b : ℕ} {g : W → W} {d : W → W → Bool}

def kept (d : W → W → Bool) (x : Input E) := bit (!refuse d x x)

theorem exact_value (built : ∀ x, Thread.Built x (g x))
    (safe : ∀ x, Plain.sound x (g x) (d x))
    (e : Input E ≃ Slot E) (x z : Input E) (v : Vec E) :
    value e d x z v = kept d x * v (e x) + kept d z * v (e z) := by
  have c (a : Input E) (j : Slot E) :
      bit (!refuse d a (e.symm j)) = if j=e a then kept d a else 0 := by
    by_cases eq : j=e a
    · subst j
      rw [e.symm_apply_apply,ite_eq_left rfl];rfl
    have ne : a≠e.symm j := fun t => eq ((e.apply_symm_apply j).symm.trans (congrArg e t.symm))
    rw [negative built safe _ _ ne,ite_eq_right eq];rfl
  have a (j : Slot E) :
      coeff e d x z j = (if j=e x then kept d x else 0) + (if j=e z then kept d z else 0) := by
    rw [←c,←c]
    exact (by decide : ∀ u w, bit (u ^^ w) = bit (!u)+bit (!w)) _ _
  change (∑ j, coeff e d x z j * v j)=_
  simp [a,add_mul,Finset.sum_add_distrib]

def Corner (u : Book E) (tag : Input E → Input b) (e : Input E ≃ Slot E)
    (x z : Input E) (v : Vec E) : Prop :=
  tag x=tag z ∧ mass v=0 ∧ blind u v ∧ v (e x)=1 ∧ v (e z)=0

theorem corner_exists (wide : 3≤E) (small : b<E) (tag : Input E → Input b)
    (e : Input E ≃ Slot E) (u : Book E) (prec : 4*E≤q)
    (ok : Accurate u q) (low : u.total q ≤ q*2^E) :
    ∃ x z v, Corner u tag e x z v := by
  obtain ⟨g,_,built⟩ := Thread.build
  obtain ⟨r,_,safe,cheap⟩ := LocalGate.through_scale built E
  have yes (i : Input E) : kept r i = 1 := by
    have hit : refuse r i i ≠ true := by
      intro miss
      have bad := gap built i miss
      rw [charge,cheap E le_rfl] at bad
      omega
    rw [kept,Bool.eq_false_iff.mpr hit];rfl
  rcases gate_or_mismatch built safe wide small tag e u prec ok low with
    ⟨x,fault⟩|⟨x,z,same,v,even,unseen,different⟩
  · rw [charge,cheap E le_rfl] at fault
    omega
  rw [exact_value built safe,yes,yes,one_mul,one_mul] at different
  have alt := (by decide : ∀ i j : F, i+j ≠ 0 → (i=1 ∧ j=0) ∨ (j=1 ∧ i=0)) _ _ different
  exact alt.elim (fun a => ⟨x,z,v,same,even,unseen,a⟩)
    (fun a => ⟨z,x,v,same.symm,even,unseen,a⟩)

/-- The same mask that is invisible to one side tests one real ticket.
    A value of zero here is precisely the refusal of that ticket. -/
theorem diagnostic {u : Book E} {tag : Input E → Input b} {e : Input E ≃ Slot E}
    {x z : Input E} {v : Vec E} (test : Corner u tag e x z v)
    (built : ∀ x, Thread.Built x (g x)) (safe : ∀ x, Plain.sound x (g x) (d x)) :
    Stars.live (g (code x x)) (Shores.repeated (code x x) false) ∧
    (value e d x z v = 0 ↔ refuse d x x = true) ∧
    (value e d x z v = 0 → 3≤charge g d x) ∧
    (charge g d x < 3 → value e d x z v = 1) := by
  have v0 : value e d x z v = kept d x := by
    rw [exact_value built safe, test.2.2.2.1,test.2.2.2.2,mul_one,mul_zero,add_zero]
  have act := (Plain.zero_live (built _)).mpr ((typed x x).mpr rfl)
  rw [v0]
  have a : kept d x = 0 ↔ refuse d x x = true := by
    unfold kept
    cases refuse d x x <;> decide
  refine ⟨act,a,fun no => gap built x (a.mp no),fun low => ?_⟩
  have h : refuse d x x ≠ true := fun no => low.not_ge (gap built x no)
  rw [kept,Bool.eq_false_iff.mpr h];rfl

end
end FinalWeave.Mask
#print axioms FinalWeave.Mask.exact_value
#print axioms FinalWeave.Mask.corner_exists
#print axioms FinalWeave.Mask.diagnostic
