import PNP.ArithmeticTransfer

/-!
One additional clock tick removes the entire tape state from the
answer. Until the original halt the simulation is unchanged. At the
halted head the local rule writes a permanent plain Boolean state.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open Complexity PNP PNP.TriangleSimulation ClockBridge
variable (P : OneHead)

abbrev Cell := P.Cell ⊕ Bool
def halted (s : P.Cell) : Option Bool := s.2.2.bind P.result

def step' : Rule (Cell P)
  | _, .inr b, _ => .inr b
  | .inl a, .inl s, .inl t =>
      match halted P s with
      | some b => .inr b
      | none => .inl (P.update a s t)
  | _, s, _ => s

def seed (s : Fin 5) : Cell P := .inl (P.localRule.seed s)
def current (w : Word) (t : ℕ) := orbit P.next t (P.start w)
def state (w : Word) (t : ℕ) := orbit (step (step' P)) t (initial (seed P) w)

theorem initial_line (w : Word) :
    state P w 0 = fun i => Sum.inl (P.line (current P w 0) i) := by
  funext i
  exact congrArg Sum.inl (P.presentation.start_line w i).symm

theorem iterate {A : Type} (f : A → A) (v : A) (n : ℕ) :
    orbit f (n+1) v=f (orbit f n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ih (f v)

theorem keeps (w : Word) (t : ℕ) (b : Bool) (h : state P w t 0=.inr b) :
    state P w (t+1) 0=.inr b := by
  rw [state,iterate]
  change step' P (state P w t (0-1)) (state P w t 0) (state P w t (0+1))=_
  rw [h];rfl

theorem writes (w : Word) (t : ℕ) (b : Bool)
    (full : state P w t=fun i => Sum.inl (P.line (current P w t) i))
    (pos : (current P w t).pos=0) (out : P.result (current P w t).control=some b) :
    state P w (t+1) 0=.inr b := by
  rw [state,iterate]
  change step' P (state P w t (0-1)) (state P w t 0) (state P w t (0+1))=_
  rw [full]
  simp [step',halted,OneHead.line,pos,out]

theorem ordinary (w : Word) (t : ℕ)
    (full : state P w t=fun i => Sum.inl (P.line (current P w t) i))
    (go : P.result (current P w t).control=none) :
    state P w (t+1)=fun i => Sum.inl (P.line (current P w (t+1)) i) := by
  have all (i : ℤ) : halted P (P.line (current P w t) i)=none := by
    simp only [halted,OneHead.line]
    split <;> simp [go]
  funext i
  rw [state,iterate]
  change step' P (state P w t (i-1)) (state P w t i) (state P w t (i+1))=_
  rw [full,show current P w (t+1)=P.next (current P w t) from iterate _ _ _,P.transition]
  simp [step',all]

theorem stopped (w : Word) (s : ℕ) (b : Bool) (pos : (current P w s).pos=0)
    (out : P.result (current P w s).control=some b)
    (t : ℕ) (long : s<t) : state P w t 0=.inr b := by
  have track (n : ℕ) (le : n≤s) :
      state P w n 0=.inr b ∨ (state P w n=fun i => Sum.inl (P.line (current P w n) i)) := by
    induction n with
    | zero => exact Or.inr (initial_line P w)
    | succ n ih =>
      rcases ih (by omega) with done|a
      · exact Or.inl (keeps P w _ _ done)
      cases h : P.result (current P w n).control with
      | none => exact Or.inr (ordinary P w _ a h)
      | some v =>
        have same : current P w s=current P w n :=
          orbit_stays P.next (P.start w) _ _ (by omega) (P.stopped _ h)
        rw [same] at pos out
        exact Or.inl (writes P w _ _ a pos out)
  have fin : state P w (s+1) 0=.inr b := by
    rcases track s le_rfl with done|a
    · exact keeps P w _ _ done
    · exact writes P w _ _ a pos out
  have long' : s+1≤t := long
  clear long
  induction t, long' using Nat.le_induction with
  | base => exact fin
  | succ n _ ih => exact keeps P w _ _ ih

/-- Times and readout for this ONE physical machine on all inputs. -/
theorem physical {L : Language} (a : L∈Complexity.P) :
    ∃ Q : OneHead, ∃ d : ℕ, 0<d ∧ ∀ w : Word, ∀ t≥radius d w,
      state Q w t 0=.inr (decide (w∈L)) := by
  obtain ⟨d,k,M,T,hdec,htime⟩ := Set.mem_iUnion.mp a
  obtain ⟨N,hN⟩ := M.exists_singleTape_decidesInTime hdec
  obtain ⟨Q,hQ⟩ := ClockBridge.markedSweep N
  have hb := NTM.singleTapeSimTime_bigO (k:=k) htime
  obtain ⟨e,he,clock⟩ := shifted_clock (NTM.singleTapeSimTime_bigO (k:=0) hb)
  refine ⟨Q,e+1,Nat.succ_pos _,fun w t le => ?_⟩
  obtain ⟨c,r,hr,reach,halt,yes,no⟩ := hN w
  obtain ⟨s,hs,pos,out⟩ := hQ w r c reach halt
  have bound : s≤(w.length+2)^e := by
    apply hs.trans
    refine le_trans ?_ (clock w.length)
    change 16*(r+1)^2 ≤ 16*(NTM.singleTapeSimTime k T w.length+w.length+1)^2
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have bit : decide (c.output.cells 1 = Γ.one)=decide (w∈L) := by
    by_cases h : w∈L
    · simp [h,yes h]
    · simp [h,no h]
  rw [bit] at out
  exact stopped Q w s _ pos out t
    (lt_of_lt_of_le (lt_of_le_of_lt bound (Nat.pow_lt_pow_right (by omega)
      (Nat.lt_succ_self e))) le)

end
end VerifierLift.Single
