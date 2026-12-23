import OwnFilter

/-! A carried ONE cannot produce the final contradiction on an
authenticated verdict writer. Under a single ordered high/low test,
a stronger filter also prevents setting the verdict latch.
No requirement of complete histories is placed on old rows. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant
open Quant.Tickets
open NativeJoin (prior Loc Old)
open scoped Classical
noncomputable section

variable {P : Packet} {Z : Zones P.D.toTM} {b : Bool}
    {A R : BoolInv 2 P.D.toTM.Q} {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}

/-- No register may have a spurious start symbol, and cell zero
survives every write, including a transition acting on the marker. -/
def startOK (P : Packet) := ∀ u, viewCell P.cfg u=Γ.start ↔ index u=0

def closed (P : Packet) (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ r∈Stop.positive P, testTrialBits P.D.toTM P.cfg P.d P.w P.state A r=true

def high (h : ℕ) : Addr := two (Writable.work (h+1)) (Writable.work h)
def ink : Ink := two Γ.zero Γ.one

/-- The two slots have this order because the prospective low
cell is a target, whereas the high cell is a compulsory old read. -/
def denies (P : Packet) (Z : Zones P.D.toTM) (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ t (m : Meta P.D.toTM.Q), t<P.d → m.state=Z.readHi →
    NativeFits P.w t m (high m.workHead) →
    A t m (high m.workHead) ink≠true

def measured (P : Packet) (Z : Zones P.D.toTM) (b : Bool)
    (R : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m a v, (∀ i, addressAtMost (2^P.w-1) (a i)) →
    (R t m a v=true ↔ Hold Z b (Stop.project P.w m) a v)

theorem direct (reads : measured P Z b R) {u : Ink} (fit : NativeFits P.w t m a) :
    R t m a u=true ↔ Hold Z b m a u := by
  rw [reads _ _ _ _ fit.2.2.2.2]
  have e : Stop.project P.w m=m := by
    rw [Stop.project,Stop.clip,Stop.clip,Stop.clip,Nat.fromBits_toBits fit.2.1,
      Nat.fromBits_toBits fit.2.2.1,Nat.fromBits_toBits fit.2.2.2.1]
  rw [e]

theorem preserved (old : authentic a (fun i => v (.inl i))) :
    authentic a (Staged.contents P m a v) := by
  intro i
  have prev : v (.inl i)=Γ.start ↔ index (a i)=0 := old i
  have fresh (z : Γw) : z.toΓ≠Γ.start := by cases z <;> decide
  rw [Staged.contents]
  cases slot : a i with
  | work h =>
    rw [slot,index] at prev
    rw [nextCell]
    change (if m.workHead≠0 ∧ h=m.workHead then _ else v (.inl i))=Γ.start ↔ h=0
    split
    · rename_i p;exact iff_of_false (fresh _) (p.2.symm ▸ p.1)
    · exact prev
  | out h =>
    rw [slot,index] at prev
    rw [nextCell]
    change (if m.outHead≠0 ∧ h=m.outHead then _ else v (.inl i))=Γ.start ↔ h=0
    split
    · rename_i p;exact iff_of_false (fresh _) (p.2.symm ▸ p.1)
    · exact prev

theorem lift_prior (old : prior (NativeJoin.meet A R) t m a v=true) :
    prior A t m a v=true ∧ prior R t m a v=true := by
  rw [NativeJoin.prior_meet,Bool.and_eq_true] at old;exact old

/-- A strong low-cell obligation either uses the same old physical
tuple or, if the successor field wraps to zero, follows from the
protected marker. The second branch is necessary for arbitrary
unreachable old headers near the end of the representable range. -/
theorem low (fit : NativeFits P.w t m a) (cut : denies P Z A) (lt : t<P.d)
    (head : m.state=Z.readHi) (letter : v (.inr false)=Γ.one)
    (move : (Staged.after P m v).workHead=m.workHead+1)
    (old : prior A t m a v=true)
    (safe : authentic a (Staged.contents P m a v)) :
    ∀ i : Fin 2, a i=Writable.work (Stop.project P.w (Staged.after P m v)).workHead →
      Staged.contents P m a v i≠Γ.zero := by
  intro i slot bad
  have pos := fit.2.2.1
  change a i=Writable.work (Stop.clip P.w (Staged.after P m v).workHead) at slot
  rw [move] at slot
  by_cases ok : m.workHead+1<2^P.w
  · rw [Stop.clip,Nat.fromBits_toBits ok] at slot
    have value : v (.inl i)=Γ.zero := by
      rw [Staged.contents,slot,nextCell] at bad
      split at bad
      · rename_i h;omega
      · exact bad
    have q := Tickets.take old (.inl i) (.inr false)
      (show rowIndex (.inl i)<rowIndex (.inr false : Slot) from i.isLt)
      (by simp [extendAddr,slot])
    have bounded : NativeFits P.w t m (high m.workHead) := by
      refine ⟨fit.1,fit.2.1,pos,fit.2.2.2.1,?_⟩
      intro r
      fin_cases r
      · exact Nat.le_sub_one_of_lt ok
      · exact Nat.le_sub_one_of_lt pos
    apply cut _ _ lt head bounded
    simp only [Tickets.pairOK,extendAddr,slot,value,letter] at q
    exact q
  · have wrap : Stop.clip P.w (m.workHead+1)=0 := by
      rw [Stop.clip,Nat.fromBits_toBits_mod,show m.workHead+1=2^P.w by omega,Nat.mod_self]
    rw [wrap] at slot
    have marker := (safe i).mpr (by rw [slot,index])
    rw [bad] at marker
    contradiction

theorem guarded {r : Bits} (law : Law P.D.toTM Z) (reads : measured P Z b R)
    (cap : 0<P.w) (cut : b=true → denies P Z A)
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v))
    (legal : Staged.active P t m a v)
    (old : prior (NativeJoin.meet A R) t m a v=true) :
    R (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true := by
  obtain ⟨prev,good⟩ := lift_prior old
  obtain ⟨slots,heads⟩ := Early.oldFits d
  have data : R t m a (fun i => v (.inl i))=true :=
    NativeJoin.prior_at good Sum.inl (fun _ _ e => e) ((distinctB_correct _).mp legal.2.2.1)
  obtain ⟨valid,_,safe,_⟩ := (direct reads slots).mp data
  obtain ⟨_,_,correct,zone⟩ := (direct reads heads).mp (NativeJoin.heads_available good)
  have out : v (.inr true)=Γ.start → m.outHead=0 := (correct 1).mp
  have secure := preserved (P:=P) (m:=m) safe
  let w := v (.inr false)
  let o := v (.inr true)
  obtain ⟨next,enter,_,hot,latched,_⟩ :=
    law.step _ (P.cfg.input.cells m.inputHead) w o valid legal.2.1
  apply (reads _ _ _ _ slots.2.2.2.2).mpr
  refine ⟨next,?_,secure,fun strong => ?_⟩
  · intro marked
    obtain ⟨start,dir⟩ := enter marked
    have p : (Staged.after P m v).outHead=1 := by
      change moveIndex m.outHead
        (P.D.toTM.δ m.state (P.cfg.input.cells m.inputHead) (fun _ => w) o).2.2.2.2.2=1
      rw [dir,out start];rfl
    change Stop.clip P.w (Staged.after P m v).outHead=1
    rw [p,Stop.clip,Nat.fromBits_toBits (by simpa using Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) cap)]
  · obtain ⟨quiet,rule⟩ := zone strong
    refine ⟨?_,fun q => ?_⟩
    · intro alert
      obtain ⟨seen,zero⟩ := (hot alert).resolve_left quiet
      exact rule seen 0 rfl zero
    · obtain ⟨readHi,one,dir⟩ := latched q
      apply low slots (cut strong) legal.1 readHi one _ prev secure
      change moveIndex m.workHead
        ((P.D.toTM.δ m.state (P.cfg.input.cells m.inputHead) (fun _ => w) o).2.2.2.2.1 0)=_
      rw [dir];rfl

end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.preserved
#print axioms CoastlineQ.Own.low
#print axioms CoastlineQ.Own.guarded
