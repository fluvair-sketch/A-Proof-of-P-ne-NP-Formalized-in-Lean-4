import CutProbe
import TwentyCuts

/-!
Link the original Fin 10 × Bool slots to twenty independent tests
on ONE board. A single moved anomaly changes the global predicate
"all twenty fibres survived", even though nineteen survive. On the
all-live input every exact procedure has to account for every
possible position of that anomaly.
-/
namespace Elevator.Horizontal.Twenty
open Complexity DefectTensor Circuit.Twenty
open scoped Classical
noncomputable section

def number : Site ≃ Fin 20 := Fintype.equivOfCardEq (by simp [Site])
def bit (x : Env 20) (i : Site) := x (false,number i)=x (true,number i)
def survives (x : Env 20) (p : Site) := ∀ i, openAt (bit x i) i p
def survivors (x : Env 20) := Finset.univ.filter (survives x)

theorem site (x : Env 20) (p : Site) : survives x p ↔ bit x p := by
  constructor
  · intro all
    exact ((marked _ p p).mp (all p)).resolve_left (fun f => f rfl)
  · intro h i
    apply (marked _ _ _).mpr
    by_cases e : p=i
    · exact Or.inr (e ▸ h)
    exact Or.inl e

theorem target (x : Env 20) : (∀ p, survives x p) ↔ sameData x := by
  constructor
  · intro h
    funext i
    obtain ⟨p,rfl⟩ := number.surjective i
    exact (site _ _).mp (h _)
  · exact fun h p => (site _ _).mpr (congrFun h _)

theorem all_live (u : Data 20) : survivors (uniform u)=Finset.univ := by
  ext p
  exact Finset.mem_filter.trans (and_iff_left ((target (uniform u)).mpr rfl p))

theorem one_off (u : Data 20) (s : Bool) (i : Site) :
    survivors (twin (uniform u) (s,number i))=Finset.univ.erase i := by
  ext p
  rw [survivors,Finset.mem_filter,site,Finset.mem_erase,and_iff_right (Finset.mem_univ _),
    and_iff_left (Finset.mem_univ _)]
  by_cases e : p=i
  · subst p;cases s <;> simp [bit,twin,uniform]
  · have a : number p≠number i := fun h => e (number.injective h)
    cases s <;> simp [bit,twin,uniform,a,e]

theorem full_and_missing (u : Data 20) (s : Bool) (i : Site) :
    (survivors (uniform u)).card=20 ∧
    (survivors (twin (uniform u) (s,number i))).card=19 ∧
    (rawWord visible (uniform u))∈Middle.language ∧
    (rawWord visible (twin (uniform u) (s,number i)))∉Middle.language := by
  rw [all_live,one_off,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,twenty]
  exact ⟨rfl,rfl,((both_models 20).1 _ _).mpr rfl,
    mt ((both_models 20).1 _ _).mp (opposite _ _)⟩

theorem all_cuts {S : Type} {P : Controller S} {x : S} {t : List ℕ} {b : Bool}
    (ok : exactOn P x visible 20) (u : Data 20)
    (a : Run P (rawWord visible (uniform u)) x t b) :
    40≤t.length ∧ ∀ s : Bool, ∀ p : Site, ∃! j, floorCut visible t (s,number p) j :=
  ⟨(cost ok a).2,fun s p => transversal ok a (s,number p)⟩

/-- The rejected alternative has exactly one missing fibre. It is
still a positive right-hand SAT problem at the conflicting row. -/
theorem break_at (u : Data 20) (s b : Bool) (p : Site) :
    let y := twin (uniform u) (s,number p)
    let i := number p
    ∃ j, (j=2*i.val ∨ j=2*i.val+1) ∧
      (Middle.right Middle.both (slot (field y false) (field y true) j)).encode∈SAT.ThreeSAT.language ∧
      ∀ v, Middle.acceptsRight Middle.both (slot (field y false) (field y true) j) v →
        Middle.phase v=(!b) ∧ ¬∃ z, Middle.matchPlate [b] v z := by
  intro y i
  apply live_reverse
  change ¬bit (twin (uniform u) (s,number p)) p
  intro e
  have h : p∈survivors (twin (uniform u) (s,number p)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p,(site _ _).mpr e⟩
  rw [one_off] at h
  exact Finset.notMem_erase _ _ h

end
end Elevator.Horizontal.Twenty
#print axioms Elevator.Horizontal.Twenty.full_and_missing
#print axioms Elevator.Horizontal.Twenty.all_cuts
#print axioms Elevator.Horizontal.Twenty.break_at
