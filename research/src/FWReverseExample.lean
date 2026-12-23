import FWParityEnd

/-!
Unconditional negative controls.  Deleting any one row of a minimal
infeasible core gives a witness that fails just that row inside the core.
This construction uses neither a common witness selector nor a solver.
-/
namespace FinalWeave.ReverseExample
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube (forcedSet all_cores core_exists)
open CoastlineQ.Own.Cube.Bundle (Alone)
open Feedback.Native (demand)
open scoped Classical

variable {p r j : Bits} {T : Finset Bits}

theorem private_witness (core : FinalWeave.Cube.Core p T) (hr : r ∈ T) :
    ∃ c, Alone p T c r := by
  obtain ⟨c, budget, ok⟩ := core.face _ (Finset.erase_ssubset hr)
  have other : ∀ y ∈ T, y ≠ r → demand p c y :=
    fun y hy ne => ok y (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨ne, hy⟩))
  have missed : ¬demand p c r := by
    intro hit
    refine core.whole ⟨c, budget, fun y hy => ?_⟩
    by_cases e : y = r
    · exact e.symm ▸ hit
    · exact other y (Finset.mem_toList.mp hy) e
  exact ⟨c, hr, budget, fun y hy =>
    ⟨fun bad => Classical.byContradiction fun ne => bad (other y hy ne),
      fun e hit => missed (e ▸ hit)⟩⟩

/-- Every pair of distinct rows works, with one of the remaining rows
    serving as the repeated row. -/
theorem on_core (core : FinalWeave.Cube.Core p T) (large : 3 ≤ T.card)
    (hr : r ∈ T) (hj : j ∈ T) (ne : r ≠ j) :
    ∃ z, Parity.Window p (Parity.middle T r j) r j z ∧
      ¬Parity.joint p (Parity.middle T r j) r j := by
  obtain ⟨c, left⟩ := private_witness core hr
  obtain ⟨e, right⟩ := private_witness core hj
  obtain ⟨z, win, blocked, _, _⟩ := Parity.faces core large left right ne
  exact ⟨z, win, blocked⟩

/-- Arbitrarily many mandatory rows on valid negative pages.  The source
    deliberately fails the stronger real-source predicate. -/
theorem family (B : ℕ) :
    ∃ N, ∀ l ≥ N, let M := Feedback.Native.Example.source
      let p := Shore.page M l
      p ∈ Shore.dom ∧ p ∉ Shore.Q ∧ ¬Shore.real M l ∧
      B + 3 ≤ (forcedSet p).card ∧
      ∃ T, FinalWeave.Cube.Core p T ∧ ∀ r ∈ forcedSet p, ∀ j ∈ forcedSet p, r ≠ j →
        ∃ z, Parity.Window p (Parity.middle T r j) r j z ∧
          ¬Parity.joint p (Parity.middle T r j) r j := by
  obtain ⟨N, tail⟩ := ShoreFoil.cofinal (B + 3)
  refine ⟨N, fun l high => ?_⟩
  obtain ⟨valid, no, fake, ⟨P⟩⟩ := tail l high
  let p := Shore.page Feedback.Native.Example.source l
  let f : Fin (B + 3) → ↥(forcedSet p) := fun i => ⟨P.row i false, P.required i false⟩
  have inj : Function.Injective f := fun i j eq =>
    (P.different i false j false (congrArg Subtype.val eq)).1
  have size : B + 3 ≤ (forcedSet p).card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj
  obtain ⟨T, core⟩ := core_exists valid no
  have inside : forcedSet p ⊆ T := all_cores core
  have big := size.trans (Finset.card_le_card inside)
  exact ⟨valid, no, fake, size, T, core, fun r hr j hj ne =>
    on_core core (by omega) (inside hr) (inside hj) ne⟩

theorem sample :
    ∃ (p : Bits) (A : List Bits) (r j z : Bits),
      p ∈ Shore.dom ∧ p ∉ Shore.Q ∧ Parity.Window p A r j z ∧ ¬Parity.joint p A r j := by
  obtain ⟨N, tail⟩ := family 0
  obtain ⟨valid, no, _, size, T, _, windows⟩ := tail N le_rfl
  obtain ⟨r, hr, j, hj, ne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) size)
  obtain ⟨z, win, blocked⟩ := windows r hr j hj ne
  exact ⟨_, Parity.middle T r j, r, j, z, valid, no, win, blocked⟩

#print axioms private_witness
#print axioms on_core
#print axioms family
#print axioms sample
end FinalWeave.ReverseExample
