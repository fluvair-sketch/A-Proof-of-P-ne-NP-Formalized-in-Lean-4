import HistoryLower
import Complexitylib.Models.TuringMachine.UTM.Encoding
import Complexitylib.Models.TuringMachine.Witness.Verifier

/-!
Enumerate transition tables, with no enumeration of time/space functions
and no effective enumeration of correct deciders. A normalized machine
runs on exactly the same tapes in exactly the same number of steps.
-/
namespace Elevator.History
open Complexity Finset KnotRoundTrip.Next Wall
open scoped Classical
noncomputable section

abbrev Table (n q : ℕ) := Fin q × Fin q ×
  (Fin q → Γ → (Fin n → Γ) → Γ → Fin q × (Fin n → Γw) × Γw × Dir3 × (Fin n → Dir3) × Dir3)
def allowed {n q : ℕ} (a : Table n q) :=
  ∀ b i w o, let (_,_,_,d,v,e) := a.2.2 b i w o
    (i=Γ.start → d=Dir3.right) ∧ (∀ j, w j=Γ.start → v j=Dir3.right) ∧
    (o=Γ.start → e=Dir3.right)
abbrev Book := Σ n : ℕ, Σ q : ℕ, {a : Table n q // allowed a}

def machine (c : Book) : TM c.1 where
  Q := Fin c.2.1
  qstart := c.2.2.val.1
  qhalt := c.2.2.val.2.1
  δ := c.2.2.val.2.2
  δ_right_of_start := c.2.2.property

variable {n : ℕ} {M : TM n} {T : ℕ → ℕ}

def named (M : TM n) : Book :=
  ⟨n,Fintype.card M.Q,⟨(M.normalize.qstart,M.normalize.qhalt,M.normalize.δ),
    M.normalize.δ_right_of_start⟩⟩
theorem represents (M : TM n) : machine (named M)=M.normalize := rfl

abbrev Good := {c : Book // ∃ T, (machine c).DecidesInTime Circuit.closed T}
def canonical (c : Good) : Tester :=
  ⟨c.val.1,machine c.val,c.property.choose,c.property.choose,
   TM.decidesInTimeSpace_of_decidesInTime c.property.choose_spec⟩

def indexFor (h : M.DecidesInTime Circuit.closed T) : Good :=
  ⟨named M,T,M.normalize_decidesInTime h⟩
theorem control (h : M.DecidesInTime Circuit.closed T) :
    (canonical (indexFor h)).tm=M.normalize := rfl

set_option synthInstance.maxSize 2048 in
theorem codes : Countable Good := by
  unfold Good Book Table
  infer_instance

theorem shared :
    ∃ x : ∀ k, Inside.Data k, ∀ c : Good, ∃ a : ℕ, ∀ k, 6≤k → a<2^(k^3/4) →
      Long (canonical c) (x k) := by
  by_cases ex : Nonempty Good
  · let _ := codes
    let _ := ex
    obtain ⟨f,onto⟩ := exists_surjective_nat Good
    obtain ⟨x,p⟩ := simultaneous (fun i => canonical (f i))
    refine ⟨x,fun c => ?_⟩
    obtain ⟨a,rfl⟩ := onto c
    exact ⟨a,fun k h e => p k h _ e⟩
  · exact ⟨fun _ _ => false,fun c => (ex ⟨c⟩).elim⟩

theorem late (a : ℕ) {k : ℕ} (le : a≤k) (big : 6≤k) : a<2^(k^3/4) := by
  have enough : 36*k ≤ k^3 := by
    have t := Nat.mul_le_mul_right k (Nat.pow_le_pow_left big 2)
    rw [show 6^2=36 by decide,← Nat.pow_succ] at t
    exact t
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))

end
end Elevator.History
#print axioms Elevator.History.codes
#print axioms Elevator.History.shared
