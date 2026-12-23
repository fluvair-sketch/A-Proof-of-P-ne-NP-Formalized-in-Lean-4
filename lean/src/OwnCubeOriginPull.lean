import OwnCubeOriginMask

/-! Move a failure from the end of a real prefix to its initial
address pair. One old selection reads that same target. Another
reads the work and output heads. The two implications are distinct. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open NativeJoin (prior Old)
variable {P : Packet} {G C : RawCircuit} {a b : Addr} {r : Bits}
    {i : ℕ} {m : Meta P.D.toTM.Q} {v : Old}

theorem Static.extended (s : Static P C G b)
    (fit : ∀ j, addressAtMost (2^P.w-1) (a j))
    (i : ℕ) (m : Meta P.D.toTM.Q) (y : Ink) :
    inv P G i m a y=true ↔ inv P C i m a y=true ∧ a≠b := by
  have low (n) : Stop.clip P.w n<2^P.w :=
    (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have same (D : RawCircuit) :
      inv P D (Stop.clip P.w i) (Stop.project P.w m) a y=inv P D i m a y :=
    congrArg (Binary.observe D) (Stop.sameQuery ..)
  rw [←same G,←same C]
  exact s _ _ _ _ ⟨low _,low _,low _,low _,fit⟩

theorem Static.previous (s : Static P C G b)
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure i m a v))
    (on : Staged.active P i m a v) (old : prior (inv P G) i m a v=true) :
    a≠b ∧ Slice.heads m≠b ∧ prior (inv P C) i m a v=true := by
  obtain ⟨target,heads⟩ := Early.oldFits dec
  have read := NativeJoin.prior_at old Sum.inl (fun _ _ k => k)
    ((distinctB_correct _).mp on.2.2.1)
  have eq : NativeJoin.heads m=Slice.heads m := by funext j;fin_cases j <;>rfl
  have notHead := ((s _ _ _ _ heads).mp (NativeJoin.heads_available old)).2
  refine ⟨((s _ _ _ _ target).mp read).2,eq ▸ notHead,?_⟩
  have fits (j : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a j) := by
    cases j with
    | inl j => exact target.2.2.2.2 j
    | inr d =>
      cases d
      · exact Nat.le_sub_one_of_lt target.2.2.1
      exact Nat.le_sub_one_of_lt target.2.2.2.1
  have support (g : Fin 2 → Fin 2 ⊕ Bool) :=
    s.extended (a:=fun j => extendAddr m a (g j)) (fun j => fits (g j)) i m (fun j => v (g j))
  rw [prior,testAllKeep_iff] at old ⊢
  intro u e
  have hit := old u e
  dsimp only at hit ⊢
  split
  · next apart =>
    rw [ite_eq_left apart] at hit
    exact ((support _).mp hit).1
  rfl

def Initial (P : Packet) (b : Addr) (r : Bits) :=
  decodeTrialBits (k:=2) P.w P.state r=some (.initial b)

theorem pull (s : Static P C G b)
    (only : ¬clears P.D P.w P.d P.cfg P.state C r →
      ∃ t m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧ Slice.heads m=b)
    (bad : ¬clears P.D P.w P.d P.cfg P.state G r) : Initial P b r := by
  have clear (z : Trial 2 P.D.toTM.Q)
      (dec : decodeTrialBits (k:=2) P.w P.state r=some z)
      (off : ∀ t m a v, z=.closure t m a v → Slice.heads m≠b) :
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
      by_cases e : a=b
      · exact e ▸ dec
      have old := clear _ dec (by intro _ _ _ _ h;cases h)
      apply False.elim
      apply bad
      simp only [testTrial] at old ⊢
      split
      · next distinct =>
        rw [ite_eq_left distinct] at old
        exact (s.extended (Stop.initialBound dec) _ _ _).mpr ⟨old,e⟩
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
          have yes := ((s.extended (Stop.forbidBound dec) _ _ _).mp h).1
          rw [yes] at old
          contradiction
      rfl
    | closure t m a v =>
      apply False.elim
      apply bad
      apply (Stop.transition ..).mpr
      intro active priorG
      obtain ⟨diff,away,old⟩ := s.previous dec active priorG
      have first := clear _ dec (by
        intro t' m' a' v' eq
        cases eq
        exact away)
      have yes := (Stop.transition P (inv P C) t m a v).mp first active old
      exact (s.extended (Stop.closureBound dec) _ _ _).mpr ⟨yes,diff⟩

theorem pull_iff (s : Static P C G b) (unique : distinctB b=true)
    (only : ¬clears P.D P.w P.d P.cfg P.state C r →
      ∃ t m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧ Slice.heads m=b) :
    ¬clears P.D P.w P.d P.cfg P.state G r ↔ Initial P b r := by
  refine ⟨pull s only,fun initial => ?_⟩
  change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r=true
  unfold Initial at initial
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ initial]
  simp only [testTrial,ite_eq_left unique]
  exact fun yes => ((s.extended (Stop.initialBound initial) _ _ _).mp yes).2 rfl

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Static.previous
#print axioms CoastlineQ.Own.Cube.OriginCut.pull_iff
