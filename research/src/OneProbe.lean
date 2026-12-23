import FiberEnergy

/-!
# A single linear readout

This information-theoretic countermodel tests only the finite energy interface.
It makes no claim that the probe belongs to the native triangle inventory.
-/

open GateSelf WalshCube TraceSum FiberEnergy
open scoped Classical

namespace OneProbe

variable {r : ℕ} {Y : Type}

def watch (u v : Vec r) := dot u v

/-- Even after relabeling, the readout has at most two occupied fibers. -/
theorem classes_le_two (u : Vec r) (label : F → Y) :
    (classes (fun v => label (watch u v))).card ≤ 2 := by
  have bits : ∀ b : F, b = 0 ∨ b = 1 := by decide
  have sub : classes (fun v => label (watch u v)) ⊆ ({label 0, label 1} : Finset Y) := by
    intro y hy
    unfold classes at hy
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
    change label (watch u v) = y at hv
    rw [← hv]
    rcases bits (watch u v) with h | h <;> simp [h]
  refine (Finset.card_le_card sub).trans ?_
  simpa using Finset.card_insert_le (label 0) ({label 1} : Finset Y)

private theorem exhausted (W : Vec r → Y) {s : Finset (Vec r)} {a : Vec r}
    (ha : a ∈ s) (hs : (∑ b ∈ s, energy W b) ≤ 0) : energy W a = 0 := by
  have nn (b : Vec r) (_ : b ∈ s) : 0 ≤ energy W b := by
    unfold energy
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact (Finset.sum_eq_zero_iff_of_nonneg nn).mp
    (le_antisymm hs (Finset.sum_nonneg nn)) a ha

/-- The constant character and the watched character exhaust the total energy. -/
private theorem encoded (u : Vec r) (hn : u ≠ 0) (label : F → Y)
    (hi : Function.Injective label) (a : Vec r) :
    energy (fun v => label (watch u v)) a = if a = 0 ∨ a = u then 1 else 0 := by
  let W := fun v => label (watch u v)
  have h0 : energy W 0 = 1 := (unit_iff W 0).mpr fun v w _ =>
    (zero_char v).trans (zero_char w).symm
  have hu : energy W u = 1 := by
    apply (unit_iff W u).mpr
    intro v w h
    change label (dot u v) = label (dot u w) at h
    simp only [chi, hi h]
  change energy W a = _
  by_cases h : a = 0 ∨ a = u
  · rw [ite_eq_left h]
    rcases h with rfl | rfl
    · exact h0
    · exact hu
  rw [ite_eq_right h]
  have ha : a ∈ (Finset.univ.erase (0 : Vec r)).erase u :=
    Finset.mem_erase.mpr ⟨fun e => h (.inr e),
      Finset.mem_erase.mpr ⟨fun e => h (.inl e), Finset.mem_univ a⟩⟩
  have hu' : u ∈ Finset.univ.erase (0 : Vec r) :=
    Finset.mem_erase.mpr ⟨hn, Finset.mem_univ u⟩
  apply exhausted W ha
  rw [Finset.sum_erase_eq_sub hu', Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Vec r)),
    total, h0, hu]
  have bound : ((classes W).card : ℚ) ≤ 2 := by exact_mod_cast classes_le_two u label
  linarith only [bound]

theorem needle (u : Vec r) (hn : u ≠ 0) (a : Vec r) :
    energy (watch u) a = if a = 0 ∨ a = u then 1 else 0 :=
  encoded u hn id Function.injective_id a

theorem blind (u : Vec r) (hn : u ≠ 0) : energy (fun _ : Vec r => ()) u = 0 := by
  let W := fun _ : Vec r => ()
  have hu : u ∈ Finset.univ.erase (0 : Vec r) :=
    Finset.mem_erase.mpr ⟨hn, Finset.mem_univ u⟩
  apply exhausted W hu
  rw [nonzero_sum]
  have bound : (classes W).card ≤ 1 := by simpa using Finset.card_le_univ (classes W)
  exact sub_nonpos.mpr (by exact_mod_cast bound)

/-- The tag changes between calls; the measured bit does not. -/
def call (u : Vec r) (τ : F) (v : Vec r) := (τ, watch u v)

def twoCalls (u v : Vec r) := (call u 0 v, call u 1 v)

theorem twoCalls_needle (u : Vec r) (hn : u ≠ 0) (a : Vec r) :
    energy (twoCalls u) a = if a = 0 ∨ a = u then 1 else 0 := by
  refine encoded u hn (fun b => (((0 : F), b), ((1 : F), b))) ?_ a
  intro x y h
  exact congrArg (fun p : (F × F) × (F × F) => p.1.2) h

end OneProbe
