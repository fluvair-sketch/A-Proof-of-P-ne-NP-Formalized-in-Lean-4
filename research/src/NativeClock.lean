import PositiveTest

/-!
# A clock inside the triangular signature

The probe advances once per layer. A triangle of radius `R` has `2 * R`
layers, so a counter modulo `2 * m` records twice the residue of `R` modulo
`m`. Halving this component loses no information.
-/

namespace NativeClock

open PNP.TriangleSimulation

/-- The radius at degree `d`, read modulo `m`. -/
def dial (m d : Nat) (w : Word) : Nat := radius d w % m

/-- All five symbols start at zero. Each product advances its left input. -/
def hand (m d : Nat) (hm : 0 < m) : Probe where
  degree := d
  size := 2 * m
  table := {
    op := fun x _ => ⟨(x.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
    seed := fun _ => ⟨0, by omega⟩
  }

private theorem ticks (m d : Nat) (hm : 0 < m) (s : Nat) (a : Fin (2 * m)) :
    (shrink (hand m d hm).table.op 1 s (fun _ => a) 0).val =
      (a.val + s) % (2 * m) := by
  induction s generalizing a with
  | zero => exact (Nat.mod_eq_of_lt a.isLt).symm
  | succ s ih =>
      refine (ih ((hand m d hm).table.op a a)).trans ?_
      change ((a.val + 1) % (2 * m) + s) % (2 * m) = (a.val + (s + 1)) % (2 * m)
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 s]

/-- The raw answer is always even and encodes the entire dial reading. -/
theorem raw (m d : Nat) (hm : 0 < m) (w : Word) :
    (hand m d hm).answer w = 2 * dial m d w := by
  refine (ticks m d hm (2 * radius d w) ⟨0, by omega⟩).trans ?_
  change (0 + 2 * radius d w) % (2 * m) = 2 * (radius d w % m)
  rw [Nat.zero_add, Nat.mul_mod_mul_left]

/-- One fixed projection followed by halving works for every word. -/
theorem read {k m d : Nat} (hm : 0 < m) (hd : 0 < d) (km : 2 * m ≤ k) (kd : d ≤ k) :
    ∃ D : List Nat → Nat, ∀ w, D (signature k w) = dial m d w := by
  have pos : 0 < 2 * m := by omega
  have hc : hand m d hm ∈ inventory k := mem_inventory.mpr ⟨⟨hd, kd⟩, ⟨pos, km⟩⟩
  obtain ⟨pick, hp⟩ := signature_component hc
  refine ⟨fun xs => pick xs / 2, ?_⟩
  intro w
  change pick (signature k w) / 2 = _
  rw [hp, raw]
  omega

/-- All degrees can be recovered by modular powering of the linear dial. -/
theorem power (m d : Nat) (w : Word) :
    dial m d w = (dial m 1 w) ^ d % m := by
  simp only [dial, radius, Nat.pow_one]
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih,
        Nat.mul_mod (((w.length + 2) % m) ^ d), Nat.mod_mod]

/-- Reducing a linear dial to a divisor gives the smaller dial. -/
theorem divides {m n : Nat} (h : m ∣ n) (w : Word) :
    dial m 1 w = dial n 1 w % m := by
  unfold dial
  exact (Nat.mod_mod_of_dvd (radius 1 w) h).symm

end NativeClock
