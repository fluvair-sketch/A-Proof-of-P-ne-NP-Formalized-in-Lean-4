import OneAnomaly
import OneWord

/-!
# A single critical finite pair supplied by the collapse hypothesis

Under collapse, one pair attains the last possible first-separation depth.
This is not an arbitrary finite collision. Its first splitting level is the
least level capable of an exact decoder on ALL original queries. The theorem
also localizes at least one genuinely new distinguishing probe.
-/
namespace LastSplit
open PNP LivePairs Seed Renewal SolverImage
open PNP.Transfer (Reader Correct)
open PNP.TriangleSimulation (Probe inventory signature_component mem_inventory)

def Hardest (a : State) : Prop := ∀ b : State, splitAt b ≤ splitAt a

def SolvableAt (k : ℕ) := ∃ r : Reader, r.level = k ∧ Correct r

theorem threshold (k : ℕ) : SolvableAt k ↔ ∀ b : State, splitAt b ≤ k := by
  constructor
  · intro ok b
    apply le_of_not_gt
    intro survives
    exact (level_iff k).mp ((split_iff k).mpr
      ⟨b.val,b.property,(depth b k).mpr survives⟩) ok
  · intro bound
    by_contra no
    obtain ⟨p,hp,sameP⟩ := (split_iff k).mp ((level_iff k).mpr no)
    let b : State := ⟨p,hp⟩
    exact Nat.not_lt_of_le (bound b) ((depth b k).mp sameP)

theorem critical (a : State) : Hardest a ↔ SolvableAt (splitAt a) := (threshold _).symm

theorem first (a : State) (ha : Hardest a) (k : ℕ) :
    SolvableAt k ↔ splitAt a ≤ k := by
  rw [threshold]
  exact ⟨fun h => h a,fun le b => (ha b).trans le⟩

/-- Nonemptiness is witnessed independently of any collapse or separation. -/
def exampleState : State :=
  ⟨((blank,[false]),(blank,[false,false])), (at_tip false).live,
    ((no_children_iff (one_bit false)).mpr rfl).1⟩

theorem under_supply (s : Weaving.Supply) :
    ∃ a, Hardest a ∧ splitAt a ≤ s.reader.level := by
  have bounded := (threshold s.reader.level).mp ⟨s.reader,rfl,s.correct⟩
  have none : ¬ JointLimit.Contact (pairs Set.univ) := by
    intro touch
    have h := one_family ((contact_iff Set.univ).mp touch)
    exact ArithmeticTransfer.source_iff_no_supply.mp h ⟨s⟩
  obtain ⟨a,_,finish⟩ := (hardest (D:=Set.univ) ⟨exampleState,Set.mem_univ _⟩).mp none
  refine ⟨a,fun b => le_of_not_gt (fun e => ?_),bounded a⟩
  exact finish b (Set.mem_univ b) ((depth b _).mpr e)

def code (x : Query) := Complexity.pair x.1 x.2

theorem detector (a : State) :
    ∃ t : Probe, t ∈ inventory (splitAt a) ∧
      (t.degree = splitAt a ∨ t.size = splitAt a) ∧
      t.answer (code a.val.1) ≠ t.answer (code a.val.2) := by
  obtain ⟨t,ht,diff⟩ : ∃ t ∈ inventory (splitAt a),
      Probe.answer t (code a.val.1) ≠ t.answer (code a.val.2) := by
    by_contra no
    apply split a
    change (inventory (splitAt a)).map (fun t => Probe.answer t (code a.val.1)) =
      (inventory (splitAt a)).map (fun t => Probe.answer t (code a.val.2))
    exact List.map_congr_left fun t h => Classical.byContradiction fun bad => no ⟨t,h,bad⟩
  obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩⟩ := mem_inventory.mp ht
  refine ⟨t,ht,?_,diff⟩
  by_contra early
  have h : t ∈ inventory (splitAt a - 1) := mem_inventory.mpr ⟨⟨lo,by omega⟩,⟨lo',by omega⟩⟩
  obtain ⟨read,hr⟩ := signature_component h
  have eq := (depth a (splitAt a - 1)).mpr (by omega)
  exact diff ((hr (code a.val.1)).symm.trans ((congrArg read eq).trans (hr (code a.val.2))))

/-- A critical pair and a new probe, both selected after fixing the actual
hypothesis. Agreement below the first split concerns entire inventories. -/
theorem under_collapse (he : Complexity.P = Complexity.NP) :
    ∃ (a : State) (k : ℕ), Hardest a ∧ k = splitAt a ∧ 0 < k ∧
      (∀ j < k, same j a.val) ∧ (∀ j, SolvableAt j ↔ k ≤ j) ∧
      ∃ t : Probe, t ∈ inventory k ∧ (t.degree = k ∨ t.size = k) ∧
        t.answer (code a.val.1) ≠ t.answer (code a.val.2) := by
  obtain ⟨s⟩ := ArithmeticTransfer.supply_of_collapse he
  obtain ⟨a,h,_⟩ := under_supply s
  obtain ⟨t,mem,fresh,ne⟩ := detector a
  have pos := (mem_inventory.mp mem).1
  exact ⟨a,splitAt a,h,rfl,lt_of_lt_of_le pos.1 pos.2,fun j hj => (depth a j).mpr hj,
    first a h,t,mem,fresh,ne⟩

theorem no_last : ArithmeticTransfer.SourceTransfer ↔ ¬ ∃ a, Hardest a := by
  rw [ArithmeticTransfer.source_iff_no_supply]
  constructor
  · rintro no ⟨a,ha⟩
    obtain ⟨r,_,hr⟩ := (critical a).mp ha
    exact no (Weaving.supply_iff_reader.mpr ⟨r,hr⟩)
  · rintro no ⟨s⟩
    obtain ⟨a,ha,_⟩ := under_supply s
    exact no ⟨a,ha⟩
end LastSplit
