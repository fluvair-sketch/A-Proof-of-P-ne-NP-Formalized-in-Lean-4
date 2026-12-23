import ForkCover

/-! # The exact cost of requiring one value per shared cell

On a marked forced parent only its active three equations are mandatory.
Minimum equation loss equals minimum bit errors, with unit weights, for
any observation and every finite sample. Context replication does not
amplify a lower bound. -/
namespace GridLoss
open MagicGrid LivePairs LiveFork
open scoped Classical
noncomputable section

def wrong (b d : Bool) : ℕ := if b=d then 0 else 1

def loss (b : Bool) (X : Grid) : ℕ :=
  ∑ i : Idx, if ok X (b,i) then 0 else 1

theorem exact_zero (b : Bool) (X : Grid) : loss b X = 0 ↔ tests b X := by
  constructor
  · intro eq i
    by_contra fail
    have h : (if ok X (b,i) then 0 else 1) ≤ loss b X :=
      Finset.single_le_sum (f:=fun j => if ok X (b,j) then 0 else 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [ite_eq_right fail,eq] at h
    omega
  · intro h
    exact Finset.sum_eq_zero fun i _ => ite_eq_left (h i)

theorem pointwise (b : Bool) (X : Grid) : wrong b (move X) ≤ loss b X := by
  by_cases z : loss b X = 0
  · rw [reads ((exact_zero _ _).mp z),wrong,ite_eq_left rfl];exact Nat.zero_le _
  · unfold wrong;split <;> omega

theorem tight (b d : Bool) : loss b (template d) = wrong b d := by
  unfold loss
  rw [Fin.sum_univ_three]
  cases b <;> cases d <;> decide

variable {I Y : Type} [Fintype I]

def bitCost (b : I → Bool) (W : I → Y) (p : Y → Bool) :=
  ∑ i, wrong (b i) (p (W i))

def squareCost (b : I → Bool) (W : I → Y) (f : Y → Grid) :=
  ∑ i, loss (b i) (f (W i))

theorem cost (b : I → Bool) (W : I → Y) (n : ℕ) :
    (∃ f, squareCost b W f ≤ n) ↔ (∃ p, bitCost b W p ≤ n) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨move ∘ f,(Finset.sum_le_sum (fun i _ => pointwise (b i) (f (W i)))).trans h⟩
  · rintro ⟨p,h⟩
    exact ⟨template ∘ p,by simpa only [squareCost,Function.comp_apply,tight,bitCost] using h⟩

/-- The active family is determined by the actual forced direction. All
six lines together have a one-fault minimum in a mixed cell. -/
theorem parity_bound (X : Grid) : 1 ≤ loss false X + loss true X := by
  by_contra bad
  have l : loss false X = 0 := by omega
  have r : loss true X = 0 := by omega
  exact incompatible ((exact_zero _ _).mp l) ((exact_zero _ _).mp r)

theorem sharp (d : Bool) : loss false (template d) + loss true (template d) = 1 := by
  rw [tight,tight];cases d <;> rfl

/-- A physical cell with n forced-left and m forced-right samples costs
at least the smaller multiplicity. This is a classical counting argument. -/
theorem cell_bound (n m : ℕ) (X : Grid) :
    min n m ≤ n * loss false X + m * loss true X := by
  have h := Nat.mul_le_mul_left (min n m) (parity_bound X)
  rw [Nat.mul_one,Nat.mul_add] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_left _ _))
    (Nat.mul_le_mul_right _ (min_le_right _ _)))

theorem attainable (n m : ℕ) : ∃ X : Grid,
    n * loss false X + m * loss true X = min n m := by
  by_cases e : n ≤ m
  · exact ⟨template true,by rw [tight,tight,min_eq_left e];simp [wrong]⟩
  · exact ⟨template false,by rw [tight,tight,min_eq_right (le_of_not_ge e)];simp [wrong]⟩
end
end GridLoss
