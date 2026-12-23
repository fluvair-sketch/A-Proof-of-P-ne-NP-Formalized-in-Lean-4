import QuantLast
import QuantTickets
import QuantSpell

/-! Normalize a genuine failed terminal transfer, preserving its
entire raw header. The ordered targets, four letters and number of
old-pair tests are now fixed by the same lookup and output-side bit. -/
namespace CoastlineQ.Quant.Canonical
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Tickets
open scoped Classical
noncomputable section
variable {M : TM 1} {P : Packet} {k : QuantOrigin.Key P.D.toTM}
  {s : Bool} {C : RawCircuit} {r : Bits}

def carriedBit (k : QuantOrigin.Key M) (s : Bool) : Γ :=
  if s then k.2.2.2 else Γ.one
def payload (k : QuantOrigin.Key M) (s : Bool) :=
  symbols (carriedBit k s) k.2.2.1 k.2.2.2

def frame (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool) (C : RawCircuit)
    (r : Bits) (j : ℕ) (m : Meta P.D.toTM.Q) :=
  let a := target m.workHead
  let v := payload k s
  r∈rows P ∧ decodeTrialBits (k:=2) P.w P.state r=some (.closure j m a v) ∧
  Staged.active P j m a v ∧ (Staged.after P m v).state=P.D.toTM.qhalt ∧
  Staged.key P m v=k ∧ decide (m.outHead=1)=s ∧
  required (reader P id (Raw.labels (width P.w) C)) j m (carriedBit k s) k.2.2.1 k.2.2.2 ∧
  (Staged.contents P m a v) 0=Γ.one

theorem normalize (codec : Stop.Codec P) (h : Side.failAt P k s C r) :
    ∃ z j m, z.take (2+5*P.w)=r.take (2+5*P.w) ∧ frame P k s C z j m := by
  obtain ⟨_,j,m,a,v,dec,step,key,mode,old,risk⟩ := h
  obtain ⟨_,⟨lt,go,inj,consistent⟩,stop⟩ := step
  obtain ⟨i,slot,one⟩ := (dangerB_correct _ _).mp risk
  subst k
  subst s
  let K := Staged.key P m v
  let bit := decide (m.outHead=1)
  let u := target m.workHead
  let p := payload K bit
  have shared : m.outHead=1 → v (.inl i)=v (.inr true) := by
    intro atOne
    exact ((consistentB_correct _ _).mp consistent) (.inl i) (.inr true)
      (by simp only [extendAddr,slot,atOne])
  have same : carriedBit K bit=v (.inl i) := by
    by_cases move : m.outHead=1
    · simp only [carriedBit,bit,move,decide_true,ite_true];exact (shared move).symm
    · have yes := one
      unfold Staged.contents at yes
      rw [slot,nextCell] at yes
      split at yes
      · rename_i impossible;exact (move impossible.2.symm).elim
      · simp only [carriedBit,bit,decide_eq_false move,Bool.false_eq_true,ite_false]
        exact yes.symm
  have bound : ∀ i, addressAtMost (2^P.w-1) (u i) := by
    have w := Stop.workBound dec
    have t := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show 1≤P.w from Nat.zero_lt_of_lt codec.fit)
    intro key
    fin_cases key
    · change 1≤2^P.w-1;omega
    · change m.workHead≤2^P.w-1;omega
  obtain ⟨z,l,first,spelt⟩ := Stop.recode_prefix dec u p bound
  have matchOld : consistentB (extendAddr m u) p=true := by
    apply aliasing
    intro e
    exact same.trans (shared e)
  have needed := extract old slot
  have out : (Staged.contents P m u p) 0=Γ.one := by
    change nextCell P.D.toTM P.cfg.input.cells m (v (.inr false)) (v (.inr true))
      (.out 1) (carriedBit K bit)=Γ.one
    rw [same,←slot]
    exact one
  refine ⟨z,j,m,first,l,spelt,⟨lt,go,distinct _,matchOld⟩,stop,rfl,rfl,?_,out⟩
  change required _ _ _ (carriedBit K bit) _ _
  rw [same];exact needed

theorem retract {j : ℕ} {m : Meta P.D.toTM.Q} (h : frame P k s C r j m) :
    Side.failAt P k s C r := by
  obtain ⟨l,d,v,stop,key,mode,required,out⟩ := h
  exact ⟨l,j,m,_,_,d,⟨⟨r,l,d⟩,v,stop⟩,key,mode,enough required,
    (dangerB_correct _ _).mpr ⟨0,rfl,out⟩⟩

theorem test {j : ℕ} {m : Meta P.D.toTM.Q} (h : frame P k s C r j m) :
    (s=true → m.outHead=1 ∧ Side.overwrite P.D.toTM k) ∧
    (s=false → m.outHead≠1 ∧ payload k s (.inl 0)=Γ.one) := by
  have mode : decide (m.outHead=1)=s := h.2.2.2.2.2.1
  constructor
  · rintro rfl
    exact ⟨of_decide_eq_true mode,Side.final_write (retract h)⟩
  · rintro rfl
    exact ⟨of_decide_eq_false mode,rfl⟩

/-- It suffices to check only the canonical challenges of one's own
lookup. This equivalence quantifies over actual encoded KEEP rows. -/
theorem avoidance (codec : Stop.Codec P) (wf : C.WellFormed (width P.w))
    (ind : Stop.inductiveOn P id (Raw.labels (width P.w) C)) :
    Side.localOK P k s C ↔ ¬∃ r j m, frame P k s C r j m := by
  constructor
  · rintro h ⟨z,j,m,t⟩
    obtain ⟨_,j',m',a,v,_,fire,addr,mode,prior,bad⟩ := retract t
    exact Bool.false_ne_true ((h.2.2 j' m' a v fire addr mode prior).symm.trans bad)
  · intro no
    by_contra bad
    obtain ⟨r,l⟩ := Side.failed wf ind bad
    obtain ⟨z,t,m,_,u⟩ := normalize codec l
    exact no ⟨z,t,m,u⟩

end
end CoastlineQ.Quant.Canonical
#print axioms CoastlineQ.Quant.Canonical.normalize
#print axioms CoastlineQ.Quant.Canonical.avoidance
