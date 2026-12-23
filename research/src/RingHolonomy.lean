import RingWalk

/-!
Two distinct notions of a direction.
1. A bit in a fixed public coordinate system.
2. An orientation carried through the prescribed identifications.
The latter has a global section precisely for an even number of
sheet exchanges. Local demands must be compared in the same frame.
-/
namespace Elevator.Circuit
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Twist := ℕ → Bool
abbrev Demand := ℕ → Port
def parity (τ : Twist) : ℕ → Bool
  | 0 => false
  | n+1 => parity τ n ^^ τ n

def orient (τ : Twist) (b : Bool) (i : ℕ) := b ^^ parity τ i
def respects (n : ℕ) (τ d : Twist) := ∀ i<n, d (i+1)=(d i ^^ τ i)
def sectionAt (n : ℕ) (τ d : Twist) := respects n τ d ∧ d n=d 0
def satisfies (n : ℕ) (A : Demand) (d : Twist) :=
  ∀ i<n, A i≠Middle.lost (d i)
def solution (n : ℕ) (τ : Twist) (A : Demand) :=
  ∃ d, sectionAt n τ d ∧ satisfies n A d

def shift (t : Bool) (z : Port) : Port := (z.1 ^^ t,z.2 ^^ t)
def inFrame (τ : Twist) (A : Demand) (i : ℕ) := shift (parity τ i) (A i)
def present (n : ℕ) (A : Demand) (b : Bool) := ∃ i<n, A i=diagPort b

theorem shift_test : ∀ s : Port, ∀ b t : Bool,
    s≠Middle.lost (b ^^ t) ↔ shift t s≠Middle.lost b := by decide

theorem transport {τ d : Twist} {n : ℕ} (ok : respects n τ d) (i : ℕ) (le : i≤n) :
    d i = orient τ (d 0) i := by
  induction i with
  | zero => exact (Bool.xor_false _).symm
  | succ i ih =>
    rw [ok i (by omega),ih (by omega)]
    simp only [orient,parity,Bool.xor_assoc]

theorem walk (n : ℕ) (τ : Twist) (b : Bool) : respects n τ (orient τ b) := by
  intro i _
  simp only [orient,parity,Bool.xor_assoc]

theorem closed_orbit (n : ℕ) (τ : Twist) (b : Bool) :
    sectionAt n τ (orient τ b) ↔ parity τ n=false := by
  rw [sectionAt,and_iff_right (walk _ _ _)]
  simp only [orient,parity,Bool.xor_false]
  cases b <;> cases parity τ n <;> decide

theorem global_section (n : ℕ) (τ : Twist) :
    (∃ d, sectionAt n τ d) ↔ parity τ n=false := by
  constructor
  · rintro ⟨d,h,e⟩
    exact (by decide : ∀ b t : Bool, b=(b ^^ t) → t=false) _ _
      (e.symm.trans (transport h n le_rfl))
  · intro p
    exact ⟨_,(closed_orbit n τ false).mpr p⟩

/-- Here the right implication really is necessary. It assumes
absence of a section FOR THE IDENTIFICATIONS ALONE. -/
theorem mobius (n : ℕ) (τ : Twist) :
    (¬∃ d, sectionAt n τ d) ↔ ∀ b, orient τ b n=(!b) := by
  rw [global_section]
  unfold orient
  cases parity τ n <;> decide

theorem sharp (n : ℕ) (τ : Twist) (A : Demand) :
    solution n τ A ↔ parity τ n=false ∧
      ¬(present n (inFrame τ A) false ∧ present n (inFrame τ A) true) := by
  constructor
  · rintro ⟨d,s,h⟩
    have legal (i : ℕ) (lt : i<n) : inFrame τ A i≠Middle.lost (d 0) := by
      apply (shift_test _ _ _).mp
      change A i≠Middle.lost (orient τ (d 0) i)
      rw [← transport s.1 _ lt.le]
      exact h i lt
    refine ⟨(global_section n τ).mp ⟨_,s⟩,?_⟩
    rintro ⟨⟨i,lt,a⟩,⟨j,le,b⟩⟩
    cases e : d 0
    · exact legal j le (by rw [e,b];rfl)
    · exact legal i lt (by rw [e,a];rfl)
  · rintro ⟨flat,no⟩
    have choose : ∃ b, ∀ i<n, inFrame τ A i≠Middle.lost b := by
      by_cases h : present n (inFrame τ A) false
      · exact ⟨false,fun i hi hit => no ⟨h,i,hi,hit⟩⟩
      · exact ⟨true,fun i hi hit => h ⟨i,hi,hit⟩⟩
    obtain ⟨b,p⟩ := choose
    exact ⟨orient τ b,(closed_orbit _ _ _).mpr flat,
      fun i hi => (shift_test _ _ _).mpr (p i hi)⟩

def differences (d : Twist) : Twist := fun i => d i ^^ d (i+1)
theorem integrate (d : Twist) (i : ℕ) : parity (differences d) i=(d 0 ^^ d i) := by
  induction i with
  | zero => simp [parity]
  | succ i ih =>
    rw [parity,ih,differences]
    exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c))=(a ^^ c)) _ _ _

theorem honest_labels {d : Twist} {n : ℕ} (same : d n=d 0) :
    sectionAt n (differences d) d ∧ parity (differences d) n=false := by
  refine ⟨⟨fun i _ => ?_,same⟩,by rw [integrate,same,Bool.xor_self]⟩
  exact (by decide : ∀ a b : Bool, b=(a ^^ (a ^^ b))) _ _

/-- Actual directed escape on the original unique-hole family,
with the original address tail unchanged. -/
theorem forced_escape {x y h : W} (p : Thread.Built x y) (hole : Shores.hole y h)
    {n : ℕ} {τ : Twist} (no : ¬∃ d, sectionAt n τ d) :
    ∃! a, Thread.escapes y (sheet false (orient τ false n)) a := by
  rw [(mobius n τ).mp no false,show sheet false (!false)=Thread.flip from rfl]
  exact ⟨Thread.flip h,(Thread.directed p hole _).1.mpr rfl,
    fun _ a => (Thread.directed p hole _).1.mp a⟩

theorem escape_iff {x y h : W} (p : Thread.Built x y) (hole : Shores.hole y h)
    (n : ℕ) (τ : Twist) :
    (∃ a, Thread.escapes y (sheet false (orient τ false n)) a) ↔
    ¬∃ d, sectionAt n τ d := by
  constructor
  · rintro ⟨a,e⟩ closed
    have t := (global_section _ _).mp closed
    rw [orient,t] at e
    exact e.2 e.1
  · exact fun bad => (forced_escape p hole bad).exists

end
end Elevator.Circuit
#print axioms Elevator.Circuit.mobius
#print axioms Elevator.Circuit.sharp
#print axioms Elevator.Circuit.honest_labels
#print axioms Elevator.Circuit.escape_iff
