import OwnFenceData
import OwnLineage
import OwnOutKeep

/-! If an internal candidate does not already admit an effective
write of ONE by a designated transition, intersect it with the
single-cell policy. All the original nonterminal rows still pass.
The proof pays attention to clipping in the two other head fields. -/
namespace CoastlineQ.Own.Fence
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Backward Lineage
open NativeJoin (Old meet prior)
open scoped Classical
noncomputable section

abbrev Pred (P : Packet) := BoolInv 2 P.D.toTM.Q

def Law (P : Packet) (b r : ℕ) (ok : P.D.toTM.Q → ℕ → Prop)
    (emit : P.D.toTM.Q → Prop) :=
  ∀ q p (i w o : Γ), q≠P.D.toTM.qhalt → ok q (p%b) → (w=Γ.start ↔ p=0) →
    let a := P.D.toTM.δ q i (fun _ => w) o
    ok a.1 (moveIndex p (a.2.2.2.2.1 0)%b) ∧
      (p=r → w≠Γ.one → (a.2.1 0).toΓ=Γ.one → emit q)

def Read (P : Packet) (b L d r : ℕ) (ok : P.D.toTM.Q → ℕ → Prop) (R : Pred P) :=
  ∀ t m a v, NativeFits P.w t m a → (R t m a v=true ↔ policy ok b L d r t m a v)

structure Basis (P : Packet) (b d r : ℕ) (ok : P.D.toTM.Q → ℕ → Prop)
    (A Z : Pred P) : Prop where
  inside : closed P A
  original : ∀ t m a v, A t m a v=true → Z t m a v=true
  mark : ∀ t m a v, NativeFits P.w t m a → A t m a v=true →
    ∀ i, a i=Writable.work m.workHead → (v i=Γ.start ↔ m.workHead=0)
  entry : ∀ m a v, NativeFits P.w d m a → A d m a v=true →
    ok m.state (m.workHead%b) ∧ ∀ i, a i=Writable.work r → v i≠Γ.one

/-- The witnessed edge changes the very cell in its old pair.
The old value, new value, effective physical write and author are
all read on this one edge. -/
def Source (P : Packet) (d r : ℕ) (emit : P.D.toTM.Q → Prop) (C : RawCircuit) :=
  ∃ t, d≤t ∧ ∃ (a : Addr) (e : Row P) (i : Fin 2),
    Kept P (allowed C) t 0 a e ∧ emit e.ctrl.state ∧
    e.ctrl.workHead=r ∧ a i=Writable.work r ∧
    e.old (.inr false)≠Γ.one ∧ e.pre.values i=e.old (.inr false) ∧
    e.put (.work r)=some Γ.one ∧ (e.post a).values i=Γ.one

variable {P : Packet} {b L d r t : ℕ} {ok : P.D.toTM.Q → ℕ → Prop}
    {emit : P.D.toTM.Q → Prop} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
    {A R : Pred P} {C : RawCircuit}

theorem prior_old (z : prior A t m a v=true) (inj : distinctB a=true) :
    A t m a (fun i => v (.inl i))=true :=
  NativeJoin.prior_at z Sum.inl (fun _ _ e => e) ((distinctB_correct _).mp inj)

theorem kept {z : Bits} (base : Basis P b d r ok A (inv P C))
    (inside : z∈Stop.positive P)
    (dec : decodeTrialBits (k:=2) P.w P.state z=some (.closure t m a v))
    (live : Staged.active P t m a v) (old : prior A t m a v=true) :
    Kept P (allowed C) t 0 a ⟨z,m,v⟩ := by
  refine ⟨inside,dec,live,?_⟩
  change prior (view P (allowed C)) t m a v=true
  rw [encoded]
  rw [prior,testAllKeep_iff] at old ⊢
  intro s h
  have p := old s h
  dsimp only at p ⊢
  split
  · rename_i dist
    rw [ite_eq_left dist] at p
    exact base.original _ _ _ _ p
  rfl

theorem capture {z : Bits} (law : Law P b r ok emit)
    (base : Basis P b d r ok A (inv P C))
    (inside : z∈Stop.positive P)
    (dec : decodeTrialBits (k:=2) P.w P.state z=some (.closure t m a v))
    (live : Staged.active P t m a v) (old : prior A t m a v=true) (late : d≤t)
    (ctl : ok m.state (m.workHead%b)) (prev : ∀ i, a i=Writable.work r → v (.inl i)≠Γ.one) :
    ok (Staged.after P m v).state ((Staged.after P m v).workHead%b) ∧
      ((∀ i, a i=Writable.work r → Staged.contents P m a v i≠Γ.one) ∨ Source P d r emit C) := by
  have active := NativeJoin.heads_available old
  have mark : v (.inr false)=Γ.start ↔ m.workHead=0 :=
    base.mark _ _ _ _ (Early.oldFits dec).2 active 0 rfl
  obtain ⟨next,tell⟩ := law m.state m.workHead (P.cfg.input.cells m.inputHead)
    (v (.inr false)) (v (.inr true)) live.2.1 ctl mark
  refine ⟨next,or_iff_not_imp_left.mpr ?_⟩
  intro failure
  push Not at failure
  obtain ⟨i,loc,one⟩ := failure
  have value := one
  rw [Staged.contents,loc,nextCell] at one
  split at one
  · rename_i e
    have same : v (.inl i)=v (.inr false) :=
      (consistentB_correct _ _).mp live.2.2.2 _ _ (by simp [extendAddr,loc,e.2])
    have before := prev i loc
    rw [same] at before
    refine ⟨t,late,a,⟨z,m,v⟩,i,kept base inside dec live old,
      tell e.2.symm before one,e.2.symm,loc,before,same,?_,value⟩
    change (if m.workHead≠0 ∧ r=m.workHead then some _ else none)=_
    rw [ite_eq_left e]
    exact congrArg some one
  exact (prev _ loc one).elim

theorem cap (live : Staged.active P t m a v) (room : L+P.d<2^P.w)
    (out : m.workHead≤L+t) :
    (Staged.after P m v).workHead≤L+(t+1) ∧ (Staged.after P m v).workHead<2^P.w := by
  have next : (Staged.after P m v).workHead≤m.workHead+1 := by
    change moveIndex m.workHead _≤_
    apply (show ∀ d, moveIndex m.workHead d≤m.workHead+1 from by
      intro d;cases d <;> simp [moveIndex] <;> omega)
  have := live.1
  omega

def respects (P : Packet) (A : Pred P) :=
  ∀ t m a v, t<2^P.w → A t (Stop.project P.w m) a v=A t m a v

theorem projects (P : Packet) (G : RawCircuit) : respects P (inv P G) := by
  intro t m a v bound
  have e := Stop.sameQuery P.D P.w t m a v
  rw [show Stop.clip P.w t=t from Nat.fromBits_toBits bound] at e
  exact congrArg (Binary.observe G) e

theorem preserve {z : Bits} (law : Law P b r ok emit)
    (base : Basis P b d r ok A (inv P C)) (read : Read P b L d r ok R)
    (ar : respects P A) (rr : respects P R)
    (room : L+P.d<2^P.w) (none : ¬Source P d r emit C)
    (inside : z∈Stop.positive P)
    (dec : decodeTrialBits (k:=2) P.w P.state z=some (.closure t m a v))
    (live : Staged.active P t m a v) (old : prior (meet A R) t m a v=true) :
    meet A R (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true := by
  obtain ⟨p,q⟩ := lift_prior old
  obtain ⟨fit,_⟩ := Early.oldFits dec
  have seed := (read _ _ _ _ fit).mp (prior_old q live.2.2.1)
  obtain ⟨l,small⟩ := cap live room seed.1
  have pre := base.inside z inside
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at pre
  have got := (Stop.transition _ _ _ _ _ _).mp pre live p
  let n := Staged.after P m v
  let k := Staged.contents P m a v
  have active := live.1
  have valid : NativeFits P.w (t+1) (Stop.project P.w n) a := by
    have low (j) : Stop.clip P.w j<2^P.w := by
      rw [Stop.clip,Nat.fromBits_toBits_mod];exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact ⟨by omega,low _,low _,low _,fit.2.2.2.2⟩
  have same : (Stop.project P.w n).workHead=n.workHead := Nat.fromBits_toBits small
  refine (Bool.and_eq_true _ _).mpr ⟨got,?_⟩
  -- The circuit used below must read the projection, even on unbounded successor heads.
  change R (t+1) n a k=true
  have need : policy ok b L d r (t+1) (Stop.project P.w n) a k := by
    refine ⟨same.trans_le l,fun late => ?_⟩
    rcases eq_or_lt_of_le late with eq|later
    · subst d
      exact base.entry _ _ _ valid (by rw [ar _ _ _ _ valid.1];exact got)
    obtain ⟨ctl,prev⟩ := seed.2 (by omega)
    obtain ⟨validState,pass⟩ := capture law base inside dec live p (by omega) ctl prev
    rw [same]
    exact ⟨validState,pass.resolve_right none⟩
  rw [←rr _ _ _ _ valid.1]
  exact (read _ _ _ _ valid).mpr need

end
end CoastlineQ.Own.Fence
#print axioms CoastlineQ.Own.Fence.capture
#print axioms CoastlineQ.Own.Fence.preserve
