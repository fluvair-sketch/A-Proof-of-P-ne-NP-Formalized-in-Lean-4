import OwnDecoder

/-! Decode all residues of a field on shared wires. Each digit updates
the previous residue q to (2*q + bit) % p. Only the bit and the residue
lines vary at run time. The transition table is fixed by the modulus. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C : RawCircuit} {v : X → ℕ} {w p : ℕ}

private theorem residue_digit (a p : ℕ) :
    (2*(a/2 % p) + a%2) % p = a % p := by
  rw [← Nat.mod_add_mod _ p _, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.div_add_mod]

private theorem residue_step (pos : 0 < p)
    (upper : ∀ q < p, Has S C (fun x => v x / 2 % p = q))
    (bit : Has S C (fun x => v x % 2 = 1)) (r : ℕ) :
    Calc S C (8*p+1) (fun x => v x % p = r) := by
  let P : ℕ → X → Prop := fun q x => v x / 2 % p = q → (2*q + v x%2) % p = r
  have row (q : ℕ) (mem : q ∈ List.range p) : Calc S C 7 (P q) := by
    have next : Calc S C 6 (fun x => (2*q + v x%2) % p = r) := by
      apply ((bit.calc.and (constant S C ((2*q+1) % p = r))).or
        (bit.calc.neg.and (constant S C (2*q % p = r)))).adjust le_rfl
      intro x
      rcases Nat.mod_two_eq_zero_or_one (v x) with h | h <;> simp [h]
    exact (upper q (List.mem_range.mp mem)).calc.imp next
  apply (all (P := P) (List.range p) row).adjust (by rw [List.length_range])
  intro x
  constructor
  · intro h
    have e := h (v x/2 % p) (List.mem_range.mpr (Nat.mod_lt _ pos)) rfl
    rwa [residue_digit] at e
  intro h q _ eq
  rw [← eq, residue_digit, h]

private theorem residue_fee (p : ℕ) : (8*p+1)*p ≤ 20*(p+1)^2 := by
  rw [pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem residue (wf : C.TopologicallyWellFormed S.w) (f : Field S C w v)
    (p : ℕ) (pos : 0 < p) :
    ∃ D, More S C D (20*(p+1)^2*(w+1)) ∧ ∀ r < p, Has S D (fun x => v x % p = r) := by
  induction w generalizing v with
  | zero =>
    have zero (x : X) : v x = 0 := by
      have h := f.fit x
      rw [pow_zero] at h
      omega
    have base (r : ℕ) (_ : r ∈ Finset.range p) : Calc S C 1 (fun x => v x % p = r) := by
      apply (constant S C (0 = r)).adjust le_rfl
      simp [zero]
    obtain ⟨D,d,h⟩ := batch (P := fun r x => v x % p = r) (Finset.range p) base wf
    rw [Finset.card_range] at d
    refine ⟨D,d.le ?_,fun r hr => h r (Finset.mem_range.mpr hr)⟩
    rw [Nat.mul_one]
    exact (Nat.mul_le_mul_right p (show 1 ≤ 8*p+1 by omega)).trans (residue_fee p)
  | succ w ih =>
    obtain ⟨D,d,upper⟩ := ih f.half
    have bit : Has S D (fun x => v x % 2 = 1) := by
      apply (d.keep (f.reads 0 (Nat.succ_pos _))).change
      simp [Digit]
    obtain ⟨E,e,h⟩ := batch (P := fun r x => v x % p = r) (Finset.range p)
      (fun r _ => residue_step pos upper bit r) d.top
    rw [Finset.card_range] at e
    refine ⟨E,(d.trans e).le ?_,fun r hr => h r (Finset.mem_range.mpr hr)⟩
    rw [Nat.mul_succ _ (w+1)]
    exact Nat.add_le_add_left (residue_fee p) _

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.residue
