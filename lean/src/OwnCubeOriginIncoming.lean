import OwnCubeOriginDelayed

/-! For the delayed code, an incoming transition can fail only
at the chosen time s and literally on the ordered target (i,j).
Any later transfer is ruled out by the already verified dynamic
two-visit argument. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open NativeJoin (prior Old)
variable {P : Packet} {C D G : RawCircuit} {i j u s t : ℕ}
    {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {r : Bits}

theorem prior_lift (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (old : prior (inv P G) t m a v=true)
    (lift : ∀ b y, NativeFits P.w t m b → inv P G t m b y=true → inv P D t m b y=true) :
    prior (inv P D) t m a v=true := by
  have target := (Early.oldFits dec).1
  have fits (k : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a k) := by
    cases k with
    | inl h => exact target.2.2.2.2 h
    | inr b =>
      cases b
      · exact Nat.le_sub_one_of_lt target.2.2.1
      exact Nat.le_sub_one_of_lt target.2.2.2.1
  rw [prior,testAllKeep_iff] at old ⊢
  intro k e
  have hit := old k e
  dsimp only at hit ⊢
  split
  · next different =>
    rw [ite_eq_left different] at hit
    exact lift _ _ ⟨target.1,target.2.1,target.2.2.1,target.2.2.2.1,fun h =>
      fits (keepSelector k e h)⟩ hit
  rfl

theorem time_gate (lt : s<u) (a : Addr) : gate i j u (s+1) a ↔ a≠slot i j := by
  rw [←at_zero i j u a]
  simp [gate,show s+1≤u from lt]

theorem incoming (mask : Delayed P C G i j u s) (dyn : Dynamic P C D i j u)
    (ne : i≠j) (lt : s<u) (early : At P C u j) (limit : P.d<2^P.w)
    (only : ¬clears P.D P.w P.d P.cfg P.state C r →
      ∃ b n l y, decodeTrialBits (k:=2) P.w P.state r=some (.closure b n l y) ∧ u<b ∧ n.workHead=i)
    (bad : ¬clears P.D P.w P.d P.cfg P.state G r) :
    ∃ m v, decodeTrialBits (k:=2) P.w P.state r=some (.closure s m (slot i j) v) ∧
      Staged.active P s m (slot i j) v ∧ prior (inv P C) s m (slot i j) v=true := by
  have clear (z : Trial 2 P.D.toTM.Q)
      (dec : decodeTrialBits (k:=2) P.w P.state r=some z)
      (off : ∀ b n l y, z=.closure b n l y → ¬(u<b ∧ n.workHead=i)) :
      testTrial P.D.toTM P.cfg P.d (inv P C) z=true := by
    by_contra failed
    obtain ⟨b,n,l,y,h,e⟩ := only (by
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
      have old := clear _ dec (by intro _ _ _ _ h;cases h)
      apply False.elim
      apply bad
      simp only [testTrial] at old ⊢
      split
      · next distinct =>
        rw [ite_eq_left distinct] at old
        exact (mask.extend (Nat.two_pow_pos _) (Stop.initialBound dec) _ _).mpr
          ⟨old,.inl (Nat.zero_le _)⟩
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
          have yes := ((mask.extend (active.1.trans_lt limit) (Stop.forbidBound dec) _ _).mp h).1
          rw [yes] at old
          contradiction
      rfl
    | closure t m a v =>
      have fail := mt (Stop.transition P (inv P G) t m a v).mpr bad
      have active : Staged.active P t m a v :=
        Classical.byContradiction fun off => fail (fun yes _ => (off yes).elim)
      have old : prior (inv P G) t m a v=true :=
        Classical.byContradiction fun off => fail (fun _ yes => (off yes).elim)
      have priorC : prior (inv P C) t m a v=true :=
        prior_lift dec old (fun b y fits h => ((mask _ _ b y fits).mp h).1)
      have later (after : s<t) : gate i j u (t+1) a ∧ (u<t → m.workHead≠i) := by
        have priorD : prior (inv P D) t m a v=true := by
          refine prior_lift dec old (fun b y fits hit => (dyn _ _ _ _ fits).mpr ?_)
          obtain ⟨ok,q⟩ := (mask _ _ _ _ fits).mp hit
          exact ⟨ok,q.resolve_left after.not_ge⟩
        obtain ⟨x,y,_⟩ := dyn.advance ne early dec active priorD
        exact ⟨x,y⟩
      have before := clear _ dec (by
        intro t' m' a' v' eq
        cases eq
        exact fun q => (later (lt.trans q.1)).2 q.1 q.2)
      have next := (Stop.transition P (inv P C) t m a v).mp before active priorC
      have deny : ¬(t+1≤s ∨ gate i j u (t+1) a) := fun take =>
        fail (fun _ _ => (mask.extend (lt_of_le_of_lt active.1 limit) (Stop.closureBound dec) _ _).mpr
          ⟨next,take⟩)
      have eq : t=s := le_antisymm
        (le_of_not_gt fun h => deny (.inr (later h).1)) (le_of_not_gt fun h => deny (.inl h))
      subst t
      have support : a=slot i j := Classical.byContradiction fun diff =>
        deny (.inr ((time_gate lt a).mpr diff))
      subst a
      exact ⟨m,v,rfl,active,priorC⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.prior_lift
#print axioms CoastlineQ.Own.Cube.OriginCut.incoming
