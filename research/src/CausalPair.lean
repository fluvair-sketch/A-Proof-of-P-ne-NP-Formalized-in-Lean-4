import EightPair
import CounterNet

/-! # Causal affine inputs for the two eight-slot programs -/
namespace CausalPair
open GateSelf OrthCore

/-- Each slot is a product of two fixed affine readouts. Neither readout
uses the current slot or any later one, on any input. -/
def Ordered {m : ℕ} (C : Prog m) : Prop :=
  ∀ i : Fin m, ∃ (a b : Wire (4 + m)) (c d : Vec m),
    (∀ j, i ≤ j → c j = 0 ∧ d j = 0) ∧
    ∀ u, C.trace u i = readout C.trace a c u * readout C.trace b d u

variable {m : ℕ} {C : Prog m} {i : Fin m}

private def Available (C : Prog m) (i : Fin m) (f : Addr m → F) : Prop :=
  ∃ (a : Wire (4 + m)) (c : Vec m), (∀ j, i ≤ j → c j = 0) ∧
    ∀ u, readout C.trace a c u = f u

private theorem of_factors (h : ∀ i : Fin m, ∃ f g : Addr m → F,
    Available C i f ∧ Available C i g ∧ ∀ u, C.trace u i = f u * g u) : Ordered C := by
  intro i
  obtain ⟨f, g, ⟨a, c, hc, hf⟩, ⟨b, d, hd, hg⟩, hm⟩ := h i
  refine ⟨a, b, c, d, fun j hj => ⟨hc j hj, hd j hj⟩, ?_⟩
  intro u
  rw [hf, hg, hm]

private theorem bitOne : Available C i (fun _ => 1) :=
  ⟨Wire.unit 0, 0, fun _ _ => rfl, fun _ => by simp [readout]⟩

private theorem bitZero : Available C i (fun _ => 0) :=
  ⟨0, 0, fun _ _ => rfl, fun _ => by simp [readout, Wire.eval]⟩

private theorem xBit (k : Fin 2) : Available C i (fun u => u.1 k) :=
  ⟨Net.src (Fin.castAdd m (Fin.castAdd 2 k)), 0, fun _ _ => rfl,
    fun _ => by simp [readout, data]⟩

private theorem yBit (k : Fin 2) : Available C i (fun u => u.2.1 k) :=
  ⟨Net.src (Fin.castAdd m (Fin.natAdd 2 k)), 0, fun _ _ => rfl,
    fun _ => by
      rw [readout,data,Net.src_eval,Fin.append_left,Fin.append_right]; simp⟩

private theorem mask (k : Fin m) : Available C i (fun u => u.2.2 k) :=
  ⟨Net.src (Fin.natAdd 4 k), 0, fun _ _ => rfl, fun _ => by simp [readout, data]⟩

/-- The only non-primary summand is the output of the indicated earlier slot. -/
private theorem maskPlus (k p : Fin m) (hp : p < i) :
    Available C i (fun u => u.2.2 k + C.trace u p) := by
  refine ⟨Net.src (Fin.natAdd 4 k), Pi.single p 1, ?_, ?_⟩
  · intro j hj
    have hne : j ≠ p := ne_of_gt (lt_of_lt_of_le hp hj)
    simp [hne]
  · intro u
    simp [readout, data, Pi.single_apply]

/-- In each shadow block the third slot reads the second, and the fourth
reads the first. All other factors are constants or primary inputs. -/
theorem actual : Ordered EightPair.A ∧ Ordered EightPair.B := by
  constructor
  · apply of_factors
    intro i
    fin_cases i
    · exact ⟨_, _, bitOne, xBit 0, fun _ => rfl⟩
    · exact ⟨_, _, bitZero, bitZero, fun _ => rfl⟩
    · exact ⟨_, _, bitZero, bitZero, fun _ => rfl⟩
    · exact ⟨_, _, xBit 0, xBit 1, fun _ => rfl⟩
    · exact ⟨_, _, mask 6, yBit 0, fun _ => rfl⟩
    · exact ⟨_, _, mask 7, yBit 1, fun _ => rfl⟩
    · exact ⟨_, _, maskPlus 4 5 (by decide), yBit 0, fun _ => rfl⟩
    · exact ⟨_, _, maskPlus 5 4 (by decide), yBit 1, fun _ => rfl⟩
  · apply of_factors
    intro i
    fin_cases i
    · exact ⟨_, _, mask 2, yBit 0, fun _ => rfl⟩
    · exact ⟨_, _, mask 3, yBit 1, fun _ => rfl⟩
    · exact ⟨_, _, maskPlus 0 1 (by decide), yBit 0, fun _ => rfl⟩
    · exact ⟨_, _, maskPlus 1 0 (by decide), yBit 1, fun _ => rfl⟩
    · exact ⟨_, _, bitOne, xBit 0, fun _ => rfl⟩
    · exact ⟨_, _, bitZero, bitZero, fun _ => rfl⟩
    · exact ⟨_, _, bitZero, bitZero, fun _ => rfl⟩
    · exact ⟨_, _, xBit 0, xBit 1, fun _ => rfl⟩

end CausalPair
