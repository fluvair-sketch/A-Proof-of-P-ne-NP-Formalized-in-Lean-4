import WitnessScreenCut
import WitnessScreenTall

/-!
Promise of a specified pair of legal words. A set of examined
positions is adequate if no two words agreeing on it have opposite
correct answers. Local decoding is free and may depend on the pair.
The same eight physical bits occur for every source. -/
namespace Elevator.Screen
open Complexity Complexity.SAT PNP.TriangleSimulation Finset
open scoped Classical
noncomputable section

def adequate (φ : CNF) (J : Finset ℤ) := ∀ b c : Bool,
  (∀ p∈J, symbolAt (board b φ) p=symbolAt (board c φ) p) →
  (board b φ ∈ Circuit.closed ↔ board c φ ∈ Circuit.closed)

theorem cover (φ : CNF) (J : Finset ℤ) :
    adequate φ J ↔ (φ.Satisfiable → ∃ p∈J, zone p) := by
  constructor
  · intro ok sat
    by_contra! none
    have eq := ok false true (fun q h => not_not.mp (mt (actual φ q).mp (none q h)))
    simp [language,sat] at eq
  · intro hit b c same
    by_cases sat : φ.Satisfiable
    · obtain ⟨p,here,loc⟩ := hit sat
      have diff := (actual φ p).mpr loc
      have e := same p here
      have bc : b=c := by
        cases b <;> cases c
        · rfl
        · exact (diff e).elim
        · exact (diff e.symm).elim
        · rfl
      rw [bc]
    · simp [language,sat]

theorem zero (φ : CNF) : adequate φ ∅ ↔ ¬φ.Satisfiable := by simp [cover]
theorem one (φ : CNF) : adequate φ {633} :=
  (cover _ _).mpr fun _ => ⟨633,mem_singleton_self _,by unfold zone;decide⟩

def minimum (φ : CNF) :=
  Nat.find (show ∃ r, ∃ J : Finset ℤ, J.card=r ∧ adequate φ J from ⟨_,_,rfl,one φ⟩)

theorem exact_price (φ : CNF) :
    minimum φ = if φ.Satisfiable then 1 else 0 := by
  let good : ∃ r, ∃ J : Finset ℤ, J.card=r ∧ adequate φ J := ⟨_,_,rfl,one φ⟩
  have bound : minimum φ≤1 := Nat.find_min' good ⟨_,card_singleton _,one φ⟩
  by_cases h : φ.Satisfiable
  · rw [ite_eq_left h]
    have ne : minimum φ≠0 := by
      intro e
      obtain ⟨J,size,a⟩ := Nat.find_spec good
      have z : J=∅ := card_eq_zero.mp (size.trans e)
      rw [z] at a
      exact (zero φ).mp a h
    omega
  · rw [ite_eq_right h]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' good ⟨_,card_empty,(zero φ).mpr h⟩)

def necessary : Language := {z | minimum (base z)=1}

theorem activation :
    necessary=conflict ∧ necessary=errors ∧ NPComplete necessary := by
  have f : necessary=SAT.language := by
    ext z
    simp only [necessary,Set.mem_ofPred_eq,exact_price,holds]
    by_cases h : z∈SAT.language <;> simp [h]
  exact ⟨f.trans sharp.1.symm,f.trans sharp.2.1.symm,by rw [f];exact SAT.NPComplete_language⟩

end
end Elevator.Screen
#print axioms Elevator.Screen.cover
#print axioms Elevator.Screen.exact_price
#print axioms Elevator.Screen.activation
