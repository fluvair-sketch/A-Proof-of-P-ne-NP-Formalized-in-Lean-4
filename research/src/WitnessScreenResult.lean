import PublicRead
import WitnessScreenZero

/-! Correct full-language decisions, optimal local information, and
a uniform nonoptimal observation are different requirements. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

theorem control_limited : limited Wall.control := by
  intro x y h
  have e : Wall.detect x ↔ Wall.detect y := by
    unfold Wall.detect
    rw [h.1]
    refine exists_congr fun k => and_congr_right fun _ => exists_congr fun i =>
      and_congr_right fun a => exists_congr fun j => and_congr_right fun b =>
        exists_congr fun l => and_congr_right fun c => h.2.2.2 k i j l a b c
  exact not_congr e

theorem not_limited : ¬limited Circuit.closed := by
  intro h
  have t := must_fail h (sat 0)
  exact t.elim (fun p => p Iff.rfl) (fun p => p Iff.rfl)

def inspected (L : Language) (x : Bits) : Finset ℤ :=
  if x∈L then {633} else ∅
def optimal :=
  ∃ L∈P, ∀ x, adequate (base x) (inspected L x) ∧ (inspected L x).card=minimum (base x)

theorem exact_selection : optimal ↔ P=NP := by
  constructor
  · rintro ⟨L,p,g⟩
    have eq : L=necessary := by
      ext x
      change x∈L ↔ minimum (base x)=1
      rw [←(g x).2]
      by_cases h : x∈L <;> simp [inspected,h]
    rw [eq,activation.1,sharp.1] at p
    exact SAT.NPHard_language.P_eq_NP_of_mem_P p
  · intro eq
    refine ⟨necessary,by rw [eq];exact activation.2.2.1,fun x => ?_⟩
    by_cases h : (base x).Satisfiable
    · have p : x∈necessary := (exact_price (base x)).trans (ite_eq_left h)
      rw [inspected,ite_eq_left p]
      exact ⟨one _,by rw [exact_price,ite_eq_left h,Finset.card_singleton]⟩
    · have p : x∉necessary := by
        change minimum (base x)≠1
        rw [exact_price,ite_eq_right h];decide
      rw [inspected,ite_eq_right p]
      exact ⟨(zero _).mpr h,by rw [exact_price,ite_eq_right h,Finset.card_empty]⟩

theorem unrestricted : (∀ φ, adequate φ {633}) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬optimal) :=
  ⟨one,Positive.Lap.r1_strength.trans (not_congr exact_selection).symm⟩

theorem single_run {n : ℕ} {M : TM n} (ok : History.Correct M Circuit.closed)
    (φ : CNF) :
    ∃ t, Horizontal.stopped M (board false φ) t ∧
      (board false φ).length≤t ∧
      (∀ i : ℕ, i<(board false φ).length → ∃! j,
          j<t ∧ PublicParity.firstRead M (board false φ) i j) ∧
      (minimum φ=0 ↔ ¬φ.Satisfiable) ∧ (minimum φ=1 ↔ φ.Satisfiable) := by
  have yes : board false φ∈Circuit.closed := (language _ _).mpr (by simp)
  obtain ⟨c,r,h,_⟩ := ok (board false φ)
  obtain ⟨t,g⟩ := History.counted r
  have stop : Horizontal.stopped M (board false φ) t := ⟨_,g,h⟩
  refine ⟨_,stop,PublicParity.scan ok yes stop,PublicParity.all ok yes stop,?_⟩
  by_cases s : φ.Satisfiable <;> simp [exact_price,s]

theorem complete_result :
    (∀ m, ∃ y : Bits, m<y.length ∧ ¬Outside.onWall y ∧ Outside.mistake Wall.control y) ∧
    NPComplete necessary ∧ (PNP.ArithmeticTransfer.SourceTransfer ↔ escape) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬optimal) := by
  refine ⟨fun m => ⟨board true (padding m),unbounded _ _,outside _ _,?_⟩,
    activation.2.2,replay,unrestricted.2⟩
  exact (mismatch _ _).mpr ⟨rfl,sat _⟩

end
end Elevator.Screen
#print axioms Elevator.Screen.control_limited
#print axioms Elevator.Screen.not_limited
#print axioms Elevator.Screen.exact_selection
#print axioms Elevator.Screen.single_run
#print axioms Elevator.Screen.complete_result
