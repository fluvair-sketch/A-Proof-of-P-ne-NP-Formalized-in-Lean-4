import OwnCubeOriginClock

/-! A check whose target starts at work i cannot cross the
chosen time u. Its target precedes the compulsory work-head
slot in the native KEEP selection order, so (i,j) is a required
old pair. No reversed selector is assumed. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open NativeJoin (prior Old)
variable {P : Packet} {C G : RawCircuit} {i j u t : ℕ}
    {r : Bits} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}

def At (P : Packet) (C : RawCircuit) (u j : ℕ) :=
  ∀ m a v, NativeFits P.w u m a → inv P C u m a v=true → m.workHead=j

theorem Dynamic.advance (s : Dynamic P C G i j u) (ne : i≠j)
    (early : At P C u j)
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (on : Staged.active P t m a v) (old : prior (inv P G) t m a v=true) :
    gate i j u (t+1) a ∧ (u<t → m.workHead≠i) ∧ prior (inv P C) t m a v=true := by
  obtain ⟨target,heads⟩ := Early.oldFits dec
  have read := NativeJoin.prior_at old Sum.inl (fun _ _ k => k)
    ((distinctB_correct _).mp on.2.2.1)
  have paid := (s _ _ _ _ target).mp read
  have fits (k : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a k) := by
    cases k with
    | inl h => exact target.2.2.2.2 h
    | inr b =>
      cases b
      · exact Nat.le_sub_one_of_lt target.2.2.1
      exact Nat.le_sub_one_of_lt target.2.2.2.1
  have support (g : Fin 2 → Fin 2 ⊕ Bool) :=
    s t m (fun h => extendAddr m a (g h)) (fun h => v (g h))
      ⟨target.1,target.2.1,target.2.2.1,target.2.2.2.1,fun h => fits (g h)⟩
  refine ⟨?_,?_,?_⟩
  · by_cases first : a 0=.work i
    · obtain ⟨le,last⟩ := paid.2.resolve_left (not_not.mpr first)
      refine Or.inr ⟨?_,last⟩
      rcases le.eq_or_lt with eq|lt
      · subst t
        have head := early _ _ _ target paid.1
        let x : Tickets.Slot := .inl 0
        let y : Tickets.Slot := .inr false
        have apart : extendAddr m a x≠extendAddr m a y := by
          change a 0≠.work m.workHead
          rw [first,head]
          exact fun h => ne (Writable.work.inj h)
        have pair := Tickets.take old x y (by decide) apart
        have ok : gate i j u u (Tickets.two (a 0) (.work m.workHead)) :=
          ((support (Tickets.two x y)).mp pair).2
        simp [gate,Tickets.two,first,head] at ok
      exact lt
    exact .inl first
  · intro later same
    have hit := ((s _ _ _ _ heads).mp (NativeJoin.heads_available old)).2
    exact hit.elim (fun miss => miss (by simp [NativeJoin.heads,same]))
      (fun small => later.not_ge small.1)
  rw [prior,testAllKeep_iff] at old ⊢
  intro u' e
  have hit := old u' e
  dsimp only at hit ⊢
  split
  · next apart =>
    rw [ite_eq_left apart] at hit
    exact ((support _).mp hit).1
  rfl

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Dynamic.advance
