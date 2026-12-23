import FWCube

/-! The two orientations refer to a Boolean dependency circuit. Each
coordinate is relabelled consistently at every occurrence, including the
return. No assumption about the moves of a physical puzzle is used. -/
namespace FinalWeave.Cube
open KnotRoundTrip.Next.Feedback
open KnotRoundTrip.Next.Feedback.Native
open scoped Classical
noncomputable section
variable {w : ℕ} {a d : W → W} (b : Native.Ring w a d)

def signAt (g : Fin w → Bool) (j : ℕ) :=
  (b.steps j).2 ^^ g (b.steps j).1

def fault (g : Fin w → Bool) (j : ℕ) :=
  signAt b g j ≠ signAt b g (j+1)

theorem opposite (g : Fin w → Bool) :
    signAt b g b.n = !(signAt b g 0) := by
  unfold signAt
  rw [b.chain.2]
  simp only [opp]
  exact (by decide : ∀ x y : Bool, ((!x) ^^ y) = !(x ^^ y)) _ _

theorem cannot_clear (g : Fin w → Bool) : ∃ j < b.n, fault b g j := by
  by_contra! h
  have same (j : ℕ) (m : j ≤ b.n) : signAt b g j = signAt b g 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have step := not_ne_iff.mp (show ¬(signAt b g j ≠ signAt b g (j+1)) from h j m)
      exact step.symm.trans (ih (by omega))
  have z := (same b.n le_rfl).symm.trans (opposite b g)
  exact (by decide : ∀ x : Bool, x ≠ !x) _ z

/-- Every chosen edge, including the closing edge, can carry the sole defect. -/
theorem place_one (k : ℕ) (hk : k < b.n) :
    ∃ g : Fin w → Bool, ∀ j < b.n, fault b g j ↔ j=k := by
  let coord : Fin b.n → Fin w := fun i => (b.steps i).1
  let change : Fin b.n → Bool := fun i => (b.steps i).2 ^^ decide (k < i.val)
  let g := Function.extend coord change (fun _ => false)
  have known (j : ℕ) (hj : j < b.n) : signAt b g j = decide (k<j) := by
    have eq : g (b.steps j).1 = change ⟨j,hj⟩ :=
      b.simple.extend_apply change (fun _ => false) ⟨j,hj⟩
    rw [signAt,eq]
    exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y))=y) (b.steps j).2 (decide (k < j))
  have all (j : ℕ) (hj : j ≤ b.n) : signAt b g j = decide (k<j) := by
    rcases lt_or_eq_of_le hj with h|rfl
    · exact known j h
    rw [opposite,known 0 b.pos,decide_eq_true hk]
    simp
  refine ⟨g,fun j hj => ?_⟩
  rw [fault,known j hj,all (j+1) hj]
  by_cases e : k<j
  · simp [e,show k<j+1 by omega,show j≠k by omega]
  by_cases f : k<j+1
  · simp [show j=k by omega]
  simp [e,f,show j≠k by omega]

def Twist : Prop :=
  (∀ g, ∃ j < b.n, fault b g j) ∧
  ∀ k < b.n, ∃ g, ∀ j < b.n, fault b g j ↔ j=k

theorem twist : Twist b := ⟨cannot_clear b,place_one b⟩

end
end FinalWeave.Cube
