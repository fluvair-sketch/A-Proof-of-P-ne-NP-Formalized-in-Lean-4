import CoastDecoder

/-! A joint test at the original quantifier order. Conjunction of
two admission predicates uses the same ordered addresses, letters
and writable heads on each side. On a KEEP row a failed head can be
rescued by a rejected premise of the other branch. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {k : ℕ} {Q : Type}

def meet (A B : BoolInv k Q) : BoolInv k Q :=
  fun t m a v => A t m a v && B t m a v

def prior (A : BoolInv k Q) (t : ℕ) (m : Meta Q) (a : Fin k → Writable)
    (v : Fin k ⊕ Bool → Γ) : Bool :=
  testAllKeep fun f =>
    let a' := fun i => extendAddr m a (f i)
    if distinctB a' then A t m a' (fun i => v (f i)) else true

theorem prior_meet (A B : BoolInv k Q) (t : ℕ) (m : Meta Q)
    (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ) :
    prior (meet A B) t m a v=(prior A t m a v && prior B t m a v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [prior,testAllKeep_iff,Bool.and_eq_true]
  constructor
  · intro h
    constructor
    · intro O e
      have g := h O e
      split at g <;> rename_i l
      · rw [ite_eq_left l];exact (Bool.and_eq_true _ _ |>.mp g).1
      · rw [ite_eq_right l]
    · intro O e
      have g := h O e
      split at g <;> rename_i l
      · rw [ite_eq_left l];exact (Bool.and_eq_true _ _ |>.mp g).2
      · rw [ite_eq_right l]
  · rintro ⟨h,g⟩ O e
    have x := h O e
    have y := g O e
    split
    · rename_i l
      rw [ite_eq_left l] at x y
      exact (Bool.and_eq_true _ _).mpr ⟨x,y⟩
    · rfl

variable (M : TM 1) (c : Cfg 1 M.Q) (d : ℕ) (A B : BoolInv k M.Q)

/-- Exact per-trial condition for the shared conjunction. -/
def jointRow (r : Trial k M.Q) : Bool :=
  let l := testTrial M c d A r
  let s := testTrial M c d B r
  match r with
  | .initial _ => l && s
  | .closure t m a v => !(prior A t m a v) || !(prior B t m a v) || (l && s)
  | .forbid .. => l || s

theorem trial (r : Trial k M.Q) :
    testTrial M c d (meet A B) r=jointRow M c d A B r := by
  let _ := M.decEq
  cases r with
  | initial a =>
    simp only [jointRow,testTrial]
    split <;> rfl
  | forbid t m a v =>
    simp only [jointRow,testTrial]
    split
    · simp [meet,Bool.not_and]
    · rfl
  | closure t m a v =>
    simp only [jointRow,testTrial]
    split
    · change (if prior (meet A B) t m a v then _ else _) =
        (!prior A t m a v || !prior B t m a v ||
        ((if prior A t m a v then _ else _) && (if prior B t m a v then _ else _)))
      rw [prior_meet]
      cases prior A t m a v <;> cases prior B t m a v <;> rfl
    · simp

def covered (r : Trial k M.Q) : Prop :=
  match r with
  | .forbid .. => testTrial M c d A r=true ∨ testTrial M c d B r=true
  | _ => testTrial M c d A r=true ∧ testTrial M c d B r=true

theorem safe (r : Trial k M.Q) (h : covered M c d A B r) :
    testTrial M c d (meet A B) r=true := by
  rw [trial]
  cases r with
  | initial a =>
    simp only [covered] at h
    exact (Bool.and_eq_true _ _).mpr h
  | closure t m a v =>
    simp only [covered] at h
    simp [jointRow,h.1,h.2]
  | forbid t m a v =>
    simp only [covered] at h
    exact (Bool.or_eq_true _ _).mpr h

/-- The spelling and the decoder are unchanged. Malformed rows
still use the native default branch. -/
theorem decoded (w : ℕ) (state : ℕ → Option M.Q) (r : List Bool) :
    testTrialBits M c d w state (meet A B) r=true ↔
      ∀ z : Trial k M.Q, decodeTrialBits w state r=some z →
        jointRow M c d A B z=true := by
  rw [testTrialBits]
  cases h : decodeTrialBits (k:=k) w state r with
  | none => simp
  | some z => simp [trial]

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.prior_meet
#print axioms CoastlineQ.NativeJoin.trial
#print axioms CoastlineQ.NativeJoin.decoded
