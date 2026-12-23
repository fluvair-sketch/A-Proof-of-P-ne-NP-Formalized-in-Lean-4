import OwnCubeOriginAdvance

/-! The native failures of the two-stage mask are exactly
the INIT spellings of the ordered pair (work i, work j). The
earlier time is u. The later time can be any larger time with
the indicated work head at every boundary failure. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open NativeJoin (prior Old)
variable {P : Packet} {G C : RawCircuit} {r : Bits} {i j u : ℕ}

def slot (i j : ℕ) : Addr := Tickets.two (.work i) (.work j)

theorem at_zero (i j u : ℕ) (a : Addr) : gate i j u 0 a ↔ a≠slot i j := by
  constructor
  · rintro h rfl
    simp [gate,slot,Tickets.two] at h
  intro gone
  by_cases e : a 0=.work i
  · refine Or.inr ⟨Nat.zero_le _,fun h => gone ?_⟩
    funext k
    fin_cases k
    · exact e
    exact h
  exact .inl e

theorem injective (i j : ℕ) (h : i≠j) : distinctB (slot i j)=true := by
  rw [distinctB_correct]
  intro a b same
  fin_cases a <;> fin_cases b <;> simp [slot,Tickets.two,h,Ne.symm h] at same ⊢

theorem Dynamic.pull (s : Dynamic P C G i j u) (ne : i≠j) (early : At P C u j)
    (limit : P.d<2^P.w)
    (only : ¬clears P.D P.w P.d P.cfg P.state C r →
      ∃ t m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧ u<t ∧ m.workHead=i)
    (bad : ¬clears P.D P.w P.d P.cfg P.state G r) : Initial P (slot i j) r := by
  have clear (z : Trial 2 P.D.toTM.Q)
      (dec : decodeTrialBits (k:=2) P.w P.state r=some z)
      (off : ∀ t m a v, z=.closure t m a v → ¬(u<t ∧ m.workHead=i)) :
      testTrial P.D.toTM P.cfg P.d (inv P C) z=true := by
    by_contra failed
    obtain ⟨t,m,a,v,h,e⟩ := only (by
      change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true
      rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec]
      exact failed)
    exact off _ _ _ _ (Option.some.inj (dec.symm.trans h)) e
  change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r=true at bad
  rw [testTrialBits] at bad
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rw [dec] at bad;exact (bad rfl).elim
  | some z =>
    rw [dec] at bad
    cases z with
    | initial a =>
      by_cases e : a=slot i j
      · exact e ▸ dec
      have old := clear _ dec (by intro _ _ _ _ h;cases h)
      apply False.elim
      apply bad
      simp only [testTrial] at old ⊢
      split
      · next distinct =>
        rw [ite_eq_left distinct] at old
        exact (s.extend (Nat.two_pow_pos _) (Stop.initialBound dec) _ _).mpr
          ⟨old,(at_zero ..).mpr e⟩
      rfl
    | forbid t m a v =>
      have old := clear _ dec (by intro _ _ _ _ h;cases h)
      apply False.elim
      apply bad
      simp only [testTrial] at old ⊢
      split
      · next active =>
        rw [ite_eq_left active] at old
        cases h : inv P G t m a v with
        | false => rfl
        | true =>
          have yes := ((s.extend (active.1.trans_lt limit) (Stop.forbidBound dec) _ _).mp h).1
          rw [yes] at old
          contradiction
      rfl
    | closure t m a v =>
      apply False.elim
      apply bad
      apply (Stop.transition ..).mpr
      intro active priorG
      obtain ⟨diff,away,old⟩ := s.advance ne early dec active priorG
      have first := clear _ dec (by
        intro t' m' a' v' eq
        cases eq
        exact fun h => away h.1 h.2)
      have yes := (Stop.transition P (inv P C) t m a v).mp first active old
      exact (s.extend (lt_of_le_of_lt active.1 limit) (Stop.closureBound dec) _ _).mpr ⟨yes,diff⟩

theorem Dynamic.exact (s : Dynamic P C G i j u) (ne : i≠j) (early : At P C u j)
    (limit : P.d<2^P.w)
    (only : ¬clears P.D P.w P.d P.cfg P.state C r →
      ∃ t m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧ u<t ∧ m.workHead=i) :
    ¬clears P.D P.w P.d P.cfg P.state G r ↔ Initial P (slot i j) r := by
  refine ⟨s.pull ne early limit only,fun initial => ?_⟩
  change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r=true
  unfold Initial at initial
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ initial]
  simp only [testTrial,ite_eq_left (injective i j ne)]
  exact fun yes => (at_zero ..).mp
    ((s.extend (Nat.two_pow_pos _) (Stop.initialBound initial) _ _).mp yes).2 rfl

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Dynamic.pull
#print axioms CoastlineQ.Own.Cube.OriginCut.Dynamic.exact
