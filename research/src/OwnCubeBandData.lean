import OwnCubeMajority

/-! A fixed high-bit suffix and an unrestricted low-bit prefix.
    The lower and upper witnesses may lie outside the band. -/
namespace CoastlineQ.Own.Cube.Band
open scoped Classical
noncomputable section

abbrev Bits := List Bool

def text {n : ℕ} (x : Fin n → Bool) (s : Bits) := List.ofFn x ++ s

def group (P : Bits → Prop) (n : ℕ) (s : Bits) :=
  (Finset.univ : Finset (Fin n → Bool)).filter (fun x => P (text x s))

def Lower (P : Bits → Prop) (n : ℕ) (s : Bits) :=
  ∃ w : Bits, w.length=n+s.length ∧ P w ∧
    ∀ x : Fin n → Bool, Nat.fromBitsLE w ≤ Nat.fromBitsLE (text x s)

def Upper (P : Bits → Prop) (n : ℕ) (s : Bits) :=
  ∃ w : Bits, w.length=n+s.length ∧ P w ∧
    ∀ x : Fin n → Bool, Nat.fromBitsLE w ≥ Nat.fromBitsLE (text x s)

def Small (P : Bits → Prop) (N : ℕ) :=
  ∀ (n : ℕ) (s : Bits), n+s.length=N → Lower P n s → Upper P n s →
    (group P n s).card^2 ≤ 2^n

end
end CoastlineQ.Own.Cube.Band
