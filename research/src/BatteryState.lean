import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Toy model of a complete calibration. One fixed seed records
the first threshold event, if any. A cycle reveals the preceding
capacity exactly, but its own terminal change is measured next time.
All functions are public. Only the initial seed is not read directly. -/
namespace Elevator.Battery
open scoped Classical
noncomputable section

abbrev Seed := Option ℕ
def gap (t : ℕ) : ℚ := (1/4)*(1/2)^t
def edge : ℚ := 1/2
def damage : Seed → ℕ → ℚ
  | none, _ => 0
  | some a,t => if a≤t then 2*gap a else 0
def level (a : Seed) (t : ℕ) := edge + gap t - damage a t
def live (a : Seed) (t : ℕ) := edge < level a t
def fired : Seed → ℕ → Bool
  | none,_ => false
  | some a,t => decide (a≤t)
abbrev Log (t : ℕ) := Fin t → ℚ
def log (a : Seed) (t : ℕ) : Log t := fun i => level a i.val

theorem positive (t : ℕ) : 0<gap t :=
  mul_pos (by norm_num) (pow_pos (by norm_num) _)

theorem halves (t : ℕ) : gap (t+1)=gap t/2 := by
  rw [gap,gap,pow_succ];ring

theorem falls : StrictAnti gap := by
  apply strictAnti_nat_of_succ_lt
  intro i
  rw [halves]
  linarith [positive i]

theorem loss (a : Seed) (t : ℕ) : 0≤damage a t ∧ damage a t≤edge := by
  cases a with
  | none => simp [damage,edge]
  | some m =>
    have b := falls.antitone (Nat.zero_le m)
    have v : gap 0=1/4 := by norm_num [gap]
    unfold edge
    rw [damage]
    split
    · constructor <;> linarith [positive m]
    · norm_num

theorem wear (a : Seed) : Monotone (damage a) := by
  cases a with
  | none => exact fun _ _ _ => le_rfl
  | some m =>
    intro i j le
    by_cases h : m ≤ i
    · rw [damage,damage,ite_eq_left h,ite_eq_left (h.trans le)]
    · rw [damage,ite_eq_right h];exact (loss (some m) j).1

theorem declines (a : Seed) : StrictAnti (level a) := by
  intro i j lt
  unfold level
  linarith [falls lt,wear a lt.le]

theorem range (a : Seed) (t : ℕ) : 0<level a t ∧ level a t<1 := by
  have p := positive t
  have b := falls.antitone (Nat.zero_le t)
  have v : gap 0=1/4 := by norm_num [gap]
  obtain ⟨l,r⟩ := loss a t
  unfold level
  unfold edge at r ⊢
  constructor <;> linarith

theorem alive (a : Seed) (t : ℕ) : live a t ↔ fired a t=false := by
  have p := positive t
  cases a with
  | none => simp [live,level,damage,fired,p]
  | some m =>
    by_cases le : m≤t
    · have d := falls.antitone le
      rw [live,level,damage,ite_eq_left le,fired,decide_eq_true le]
      exact iff_of_false (by linarith) (by decide)
    · rw [live,level,damage,ite_eq_right le,fired,decide_eq_false le]
      exact iff_of_true (by linarith) rfl

theorem stable (t : ℕ) : level none t=edge+gap t := by simp [level,damage]
theorem at_event (t : ℕ) : level (some t) t=edge-gap t := by
  simp only [level,damage,le_refl,ite_true];ring

theorem opposite (t : ℕ) : live none t ∧ ¬live (some t) t := by
  simp [alive,fired]

theorem first_appearance (t : ℕ) :
    log none t=log (some t) t ∧ log none (t+1)≠log (some t) (t+1) := by
  constructor
  · funext i
    simp only [log,level,damage,ite_eq_right (Nat.not_le.mpr i.isLt)]
  · intro e
    have q : level none t=level (some t) t := congrFun e (Fin.last t)
    rw [stable,at_event] at q
    linarith [positive t]

theorem remembers {a b : Seed} {u t : ℕ} (le : u≤t) (e : log a t=log b t) :
    log a u=log b u := by
  funext i
  exact congrFun e ⟨i.val,i.isLt.trans_le le⟩

theorem read_old (a : Seed) (t : ℕ) : log a (t+1) (Fin.last t)=level a t := rfl

end
end Elevator.Battery
#print axioms Elevator.Battery.declines
#print axioms Elevator.Battery.first_appearance
