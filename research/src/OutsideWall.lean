import WallControl

/-!
A sharp limit on the tested family. Even agreement on every tested
pair plus all inputs below any preassigned cutoff has a polynomial
extension. Infinitely many disagreements away from this family, for
every such polynomial extension, is the full remaining obligation.
-/
namespace Elevator.Outside
open Complexity Finset KnotRoundTrip.Next BarrierRoundTrip
open scoped Classical
noncomputable section

def onWall (y : List Bool) := ∃ (k : ℕ) (u v : Inside.Data k), y=Wall.input u v
def agrees (L : Language) := ∀ y, onWall y → (y∈L ↔ y∈Circuit.closed)
def mistake (L : Language) (y : List Bool) := ¬(y∈L ↔ y∈Circuit.closed)

theorem benchmark : agrees Wall.control := by
  rintro _ ⟨k,u,v,rfl⟩
  exact Wall.reads _ _

def short (m : ℕ) : Finset (List Bool) :=
  (range (m+1)).biUnion fun j => univ.image (List.ofFn (n:=j) (α:=Bool))
theorem small (y : List Bool) (m : ℕ) : y ∈ short m ↔ y.length≤m := by
  constructor
  · intro p
    obtain ⟨j,l,a⟩ := mem_biUnion.mp p
    obtain ⟨b,_,rfl⟩ := mem_image.mp a
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ (mem_range.mp l)
  · intro l
    exact mem_biUnion.mpr ⟨y.length,mem_range.mpr (Nat.lt_succ_of_le l),
      mem_image.mpr ⟨y.get,mem_univ _,List.ofFn_get y⟩⟩

theorem test (s : Finset (List Bool)) : FPPred (fun x => x∈s) := by
  induction s using Finset.induction_on with
  | empty => exact (FPPred.const False).of_iff fun _ => by simp
  | insert y s _ ih =>
    exact ((Board.eq_fp id_mem_FP (constFn_mem_FP y)).or ih).of_iff fun _ => by simp

def patched (L : Language) (m : ℕ) : Language :=
  {y | if y.length≤m then y∈Circuit.closed else y∈L}

theorem quick {L : Language} (fast : L∈P) (m : ℕ) : patched L m∈P := by
  have old : FPPred (fun z => z∈L) := exists_decisionFn_of_mem_P fast
  let t := (short m).filter (fun y => y∈Circuit.closed)
  have p := (test t).or ((test (short m)).not.and old)
  apply FPPred.mem_P
  apply p.of_iff
  intro y
  by_cases h : y.length≤m <;> simp [t,patched,small,h]

theorem finite_experiment (m : ℕ) :
    ∃ L∈P, ∀ y : List Bool, onWall y ∨ y.length≤m → (y∈L ↔ y∈Circuit.closed) := by
  refine ⟨_,quick Wall.fast m,fun y p => ?_⟩
  by_cases h : y.length≤m
  · simp [patched,h]
  · simpa only [patched,Set.mem_ofPred_eq,ite_eq_right h] using benchmark y (p.resolve_right h)

def obligation := ∀ L∈P, agrees L → ∀ m : ℕ,
  ∃ y : List Bool, m<y.length ∧ ¬onWall y ∧ mistake L y

theorem exact_obligation : obligation ↔ P≠NP := by
  constructor
  · intro h eq
    obtain ⟨y,_,_,no⟩ := h Circuit.closed (Circuit.fixed_level.2.1.mpr eq)
      (fun _ _ => Iff.rfl) 0
    exact no Iff.rfl
  · intro ne L p agree m
    by_contra! none
    have same : patched L m=Circuit.closed := by
      ext y
      by_cases h : y.length≤m
      · simp [patched,h]
      · have e : y∈L ↔ y∈Circuit.closed := by
          by_cases b : onWall y
          · exact agree y b
          exact not_not.mp (none y (lt_of_not_ge h) b)
        simpa only [patched,Set.mem_ofPred_eq,ite_eq_right h] using e
    have x := quick p m
    rw [same] at x
    exact ne (Circuit.fixed_level.2.1.mp x)

theorem locality (I : Language → Prop)
    (usesOnlyWall : ∀ L, agrees L → (I L ↔ I Circuit.closed))
    (separates : ∀ L∈P, ¬I L) : ¬I Circuit.closed :=
  fun h => separates Wall.control Wall.fast ((usesOnlyWall _ benchmark).mpr h)

end
end Elevator.Outside
#print axioms Elevator.Outside.finite_experiment
#print axioms Elevator.Outside.exact_obligation
#print axioms Elevator.Outside.locality
