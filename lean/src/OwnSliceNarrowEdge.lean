import OwnSliceGuard
import OwnSliceMaskData

/-! Removing the mandatory pair at t+1 disables every outgoing
KEEP there. A new failure must enter the removed set. Until the
real endpoint is identified, successor heads are kept projected. -/
namespace CoastlineQ.Own.Slice.Narrow
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

variable {P : Packet} {C G : RawCircuit} {B t i : ℕ} {m : Meta P.D.toTM.Q}
    {a : Addr} {v : Old} {r : Bits}

def Mask (P : Packet) (C G : RawCircuit) (t : ℕ) :=
  ∀ i m a v, NativeFits P.w i m a →
    (inv P G i m a v=true ↔ inv P C i m a v=true ∧ ¬(i=t+1 ∧ a=Slice.heads m))

theorem Mask.projected (mask : Mask P C G t) (clock : i<2^P.w)
    (addr : ∀ j, addressAtMost (2^P.w-1) (a j)) (m : Meta P.D.toTM.Q) (v : Ink) :
    inv P G i m a v=true ↔ inv P C i m a v=true ∧
      ¬(i=t+1 ∧ a=Slice.heads (Stop.project P.w m)) := by
  have low (x : ℕ) : Stop.clip P.w x<2^P.w :=
    (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have fit : NativeFits P.w i (Stop.project P.w m) a := ⟨clock,low _,low _,low _,addr⟩
  have e := Stop.sameQuery P.D P.w i m a v
  rw [show Stop.clip P.w i=i from Nat.fromBits_toBits clock] at e
  have move (D : RawCircuit) : inv P D i (Stop.project P.w m) a v=inv P D i m a v :=
    congrArg (Binary.observe D) e
  rw [←move G,←move C]
  exact mask _ _ _ _ fit

theorem old_iff (mask : Mask P C G t)
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.closure i m a v)) :
    prior (inv P G) i m a v=true ↔ i≠t+1 ∧ prior (inv P C) i m a v=true := by
  obtain ⟨target,headsOk⟩ := Early.oldFits d
  have fits (j : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a j) := by
    cases j with
    | inl s => exact target.2.2.2.2 s
    | inr b =>
      cases b
      · exact Nat.le_sub_one_of_lt target.2.2.1
      exact Nat.le_sub_one_of_lt target.2.2.2.1
  have test (g : Fin 2 → Fin 2 ⊕ Bool) :=
    mask i m (fun p => extendAddr m a (g p)) (fun p => v (g p))
      ⟨target.1,target.2.1,target.2.2.1,target.2.2.2.1,fun p => fits (g p)⟩
  constructor
  · intro h
    have must := ((mask _ _ _ _ headsOk).mp (NativeJoin.heads_available h)).2
    refine ⟨fun e => must ⟨e,rfl⟩,?_⟩
    rw [prior,testAllKeep_iff] at h ⊢
    intro u e
    have s := h u e
    dsimp only at s ⊢
    split
    · next dist =>
      rw [ite_eq_left dist] at s
      exact ((test _).mp s).1
    rfl
  rintro ⟨ne,h⟩
  rw [prior,testAllKeep_iff] at h ⊢
  intro u e
  have s := h u e
  dsimp only at s ⊢
  split
  · next dist =>
    rw [ite_eq_left dist] at s
    exact (test _).mpr ⟨s,fun z => ne z.1⟩
  rfl

theorem incoming (limit : B+P.d<2^P.w) (mask : Mask P C G t)
    (only : ¬clears P.D P.w P.d P.cfg P.state C r →
      ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure (t+1) m a v))
    (bad : ¬clears P.D P.w P.d P.cfg P.state G r) :
    ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧
      Staged.active P t m a v ∧ prior (inv P C) t m a v=true ∧
      inv P C (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true ∧
      a=Slice.heads (Stop.project P.w (Staged.after P m v)) := by
  have deadline : P.d<2^P.w := by omega
  have clear (z : Trial 2 P.D.toTM.Q)
      (dec : decodeTrialBits (k:=2) P.w P.state r=some z)
      (off : ∀ m a v, z≠.closure (t+1) m a v) :
      testTrial P.D.toTM P.cfg P.d (inv P C) z=true := by
    by_contra denied
    obtain ⟨m,a,v,e⟩ := only (by
      change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true
      rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec]
      exact denied)
    exact off _ _ _ (Option.some.inj (dec.symm.trans e))
  change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P G) r=true at bad
  rw [testTrialBits] at bad
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none =>
    rw [dec] at bad
    exact (bad rfl).elim
  | some z =>
    rw [dec] at bad
    cases z with
    | initial a =>
      have old := clear _ dec (by intro _ _ _ eq;cases eq)
      apply False.elim
      apply bad
      simp only [testTrial] at old ⊢
      split
      · next distinct =>
        rw [ite_eq_left distinct] at old
        exact (mask.projected (Nat.two_pow_pos _) (Stop.initialBound dec) _ _).mpr
          ⟨old,fun x => Nat.zero_ne_add_one _ x.1⟩
      rfl
    | forbid i m a v =>
      have old := clear _ dec (by intro _ _ _ eq;cases eq)
      apply False.elim
      apply bad
      simp only [testTrial] at old ⊢
      split
      · next hit =>
        rw [ite_eq_left hit] at old
        cases e : inv P G i m a v with
        | false => rfl
        | true =>
          have u := ((mask.projected (hit.1.trans_lt deadline) (Stop.forbidBound dec) m v).mp e).1
          rw [u] at old
          contradiction
      rfl
    | closure i m a v =>
      have fail := mt (Stop.transition P (inv P G) i m a v).mpr bad
      have on : Staged.active P i m a v := by
        by_contra off
        exact fail (fun h _ => (off h).elim)
      have old : prior (inv P G) i m a v=true := by
        by_contra off
        exact fail (fun _ h => (off h).elim)
      obtain ⟨away,lift⟩ := (old_iff mask dec).mp old
      have first := clear _ dec (fun _ _ _ e => away (Trial.closure.inj e).1)
      have next := (Stop.transition P (inv P C) i m a v).mp first on lift
      have pos : i+1<2^P.w := lt_of_le_of_lt on.1 deadline
      have denied : ¬inv P G (i+1) (Staged.after P m v) a (Staged.contents P m a v)=true :=
        fun e => fail (fun _ _ => e)
      have removed : i+1=t+1 ∧ a=Slice.heads (Stop.project P.w (Staged.after P m v)) := by
        by_contra no
        exact denied ((mask.projected pos (Stop.closureBound dec) _ _).mpr ⟨next,no⟩)
      have eq := Nat.succ.inj removed.1
      subst i
      exact ⟨m,a,v,rfl,on,lift,next,removed.2⟩

end
end CoastlineQ.Own.Slice.Narrow
#print axioms CoastlineQ.Own.Slice.Narrow.old_iff
#print axioms CoastlineQ.Own.Slice.Narrow.incoming
