import FWStopJoint

/-! Use only two masks from the original record, without changing the
    packet. Requiring a single pair of paid maps to read both differs
    from pricing the two times separately. -/
namespace FinalWeave.StopJoint
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot Book Accurate)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Pairs (Input)
open SquareMask (depth depth_onto)
open scoped Classical
noncomputable section
variable {u n j l : ℕ} {m : Cube.Machines} {q : Process m} {A : TM j}
    {B : Port.Board (3*u)} {p z : Bits} {s : Supply}
    {P : Pairs p n} {f : Slot (3*u) → Input n}

theorem first_and_half (r : Record q A l B) (pos : 0<u)
    (bills : charged s r P f z) :
    let S := Press.opened r (r.clock r.last+1)
    ∃ t, let U := Press.opened r t
      S={r.last} ∧ S ⊂ U ∧ U.card=2^(3*u)/2 ∧
      (∃ x y : Joint s u, x.run=Press.replay s P z f S false ∧
        y.run=Press.replay s P z f U false ∧ StopCross.meets x S ∧ StopCross.meets y U) ∧
      ∀ (w : Book (3*u)) k, 4*(3*u)≤k → Accurate w k →
        StopCross.both w S → StopCross.both w U → k*2^(3*u)<w.total k := by
  intro S
  have wide : 0<3*u := by omega
  have many : 8≤(2:ℕ)^(3*u) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤3*u)
  let h := 2^(3*u)/2
  have positive : 1<h := by unfold h;omega
  have room : h<2^(3*u) := by unfold h;omega
  obtain ⟨a,rank⟩ := depth_onto r wide (h-1) (by omega)
  let t := r.clock a+1
  let U := Press.opened r t
  have size : U.card=h := (SquareMask.event_count r a).trans (by omega)
  have single : S={r.last} := (Press.times r).2.1
  have live : U.Nonempty := Finset.card_pos.mp (by omega)
  have inside : r.last∈U := Press.Shared.contains_last r (t:=t) live
  have sub : S ⊂ U := by
    rw [single]
    refine ⟨Finset.singleton_subset_iff.mpr inside,fun rev => ?_⟩
    have le := Finset.card_le_card rev
    rw [Finset.card_singleton,size] at le
    omega
  obtain ⟨b,ub,sb⟩ := Finset.exists_of_ssubset sub
  obtain ⟨c,rc⟩ := depth_onto r wide h room
  have uc : c∉U := by
    intro mem
    have le : r.clock a ≤ r.clock c := Nat.le_of_succ_le_succ
      ((Press.time_iff ..).mp mem)
    have later := SquareMask.order_le r a c le
    omega
  obtain ⟨x,hx,_,xok⟩ := bills (r.clock r.last+1)
  obtain ⟨y,hy,_,yok⟩ := bills t
  refine ⟨t,single,sub,size,⟨x,y,hx,hy,xok,yok⟩,fun w k bound ok one two => ?_⟩
  have start : r.last∈S := single.symm ▸ Finset.mem_singleton_self _
  exact StopCross.two_cuts r.last b c start sb (fun m => uc (sub.1 m))
    inside ub uc wide bound ok one two

end
end FinalWeave.StopJoint
#print axioms FinalWeave.StopJoint.first_and_half
