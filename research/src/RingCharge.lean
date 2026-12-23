import RingPoint

/-! Count the actual straight and reverse routes on the new
public board G y, one per demand. Also measure the unconditioned
support separately. No turns are ordered in this definition. -/
namespace Elevator.Circuit
open Complexity BarrierRoundTrip
open Weave.OddCube (Corner)
open TwistSeal (Rail charge)
open scoped Classical
noncomputable section

def population (G : W → W) (y a : W) (d : Policy) (i : Corner) (s : Bool) :=
  Finset.univ.filter fun z : Port => Plain.occupied (G y) (key a (d z) z) i s

def current (G : W → W) (y a : W) (d : Policy) (i : Corner) (j : ℤ) : Rail :=
  fun b => decide (j=0) && decide ((population G y a d i b).card%2=1)

variable {G : W → W} {y a : W} {d : Policy} (g : Compile G) (s : Static.valid y a)
include g s

theorem forward (d : Policy) (i : Corner) : population G y a d i false=Finset.univ := by
  ext z
  rw [population,Finset.mem_filter]
  exact ⟨And.left,fun p => ⟨p,show ∃ w, Plain.firstRoute _ _ i w from
    ⟨_,Plain.present (g.linked _) (located g s _ _) i⟩⟩⟩

omit s in
theorem reverse_at (d : Policy) (i : Corner) (z : Port) :
    z∈population G y a d i true ↔ Stars.live (G y) (key a (d z) z) := by
  rw [population,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  exact Return.second_iff (g.linked _) _ i

theorem single (b : Bool) (ok : seen y a b) (i : Corner) :
    population G y a (fun _ => b) i true=Finset.univ.erase (Middle.lost b) := by
  ext z
  rw [reverse_at g,physical g s,and_iff_right ok,Finset.mem_erase,
      and_iff_left (Finset.mem_univ _)]

theorem local_count (pass : area G y a d) (i : Corner) :
    population G y a d i true=ports y a := by
  ext z
  rw [reverse_at g]
  exact ⟨fun t => (supported g s _).mpr ⟨_,t⟩,pass _⟩

theorem fixed_charge (b : Bool) (ok : seen y a b) (i : Corner) :
    current G y a (fun _ => b) i=charge := by
  have t : (population G y a (fun _ => b) i true).card=3 := by
    rw [single g s b ok,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Port,Middle.Slot]
  have f : (population G y a (fun _ => b) i false).card=4 := by
    rw [forward g s];simp [Port,Middle.Slot]
  funext j b'
  cases b' <;> simp [current,charge,f,t]

theorem added (b : Bool) (ok : seen y a b) (i : Corner) :
    (ports y a \ population G y a (fun _ => b) i true =
      if twoSides y a then {Middle.lost b} else ∅) := by
  rw [single g s b ok]
  by_cases t : twoSides y a
  · rw [ite_eq_left t]
    ext z
    simp only [Finset.mem_sdiff,(one_side g s t b).1,Finset.mem_erase,Finset.mem_univ,
      and_true,true_and,Finset.mem_singleton,not_ne_iff]
  · rw [ite_eq_right t,Finset.eq_empty_iff_forall_notMem]
    intro z m
    obtain ⟨p,r⟩ := Finset.mem_sdiff.mp m
    obtain ⟨c,u⟩ := (supported g s _).mp p
    have e := (physical g s _ _).mp u
    obtain ⟨v,hit,l⟩ := ok
    obtain ⟨w,cert,h⟩ := e.1
    have same := ((at_address s).1.mpr t).2 _ hit _ cert
    have equal : b=c := l.symm.trans (((join s hit cert).mp same).trans h)
    exact r (Finset.mem_erase.mpr ⟨by rw [equal];exact e.2,Finset.mem_univ _⟩)

theorem flexible_charge (pass : area G y a d) (t : twoSides y a) (i : Corner) :
    current G y a d i=(fun _ _ => false) := by
  have f : (population G y a d i false).card=4 := by
    rw [forward g s];simp [Port,Middle.Slot]
  have b : (population G y a d i true).card=4 := by
    rw [local_count g s pass i];exact (price_of_stability s).2.mp t
  funext j u
  cases u <;> simp [current,f,b]

theorem right_failure (t : twoSides y a) (b : Bool) (i : Corner)
    (n : ℕ) (x : FiberBalance.Rails) (r : ℤ → Bool)
    (sewn : PlainSeal.closed n x)
    (firstHalf : Return.cleanToMiddle (current G y a (fun _ => b) i) n x r) :
    FiberBalance.bulk n (Return.rightErrors x r)=true ∧
    ∃ j : ℤ, 0<j ∧ j≤n ∧ ∃ u, Return.defect (current G y a (fun _ => b) i) x r j u :=
  Return.compulsory (fixed_charge g s b (t b) i) n x r sewn firstHalf

/-- If only the parity of the two route counts is measured, varying
the directions yields a closed zero trace. Intermediate escape is a
separate condition on nonempty fibres, not an arithmetic consequence
of the total charge. -/
theorem zero_record (t : twoSides y a) (pass : area G y a d) (i : Corner) (n : ℕ) :
    PlainSeal.closed n (fun _ _ => false) ∧
    ∀ j u, ¬Return.defect (current G y a d i) (fun _ _ => false) (fun _ => false) j u := by
  rw [flexible_charge g s pass t i]
  exact ⟨fun _ => rfl,fun _ _ bad => bad rfl⟩

end
end Elevator.Circuit
#print axioms Elevator.Circuit.fixed_charge
#print axioms Elevator.Circuit.added
#print axioms Elevator.Circuit.flexible_charge
#print axioms Elevator.Circuit.right_failure
#print axioms Elevator.Circuit.zero_record
