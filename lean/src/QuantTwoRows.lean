import QuantCanonical

/-! One actual encoded KEEP and one actual encoded FORBID. The rows
are selected once and defeat every other raw circuit admitting the
very same two or three old ordered pairs, regardless of its size.
Only the four old symbols, not the time or head addresses, are fixed
when changing the packet size. -/
namespace CoastlineQ.Quant.Canonical
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Tickets
open scoped Classical
noncomputable section
variable {P : Packet} {k : QuantOrigin.Key P.D.toTM} {s : Bool} {C : RawCircuit}
  {z : Bits} {t : ℕ} {m : Meta P.D.toTM.Q}

def acceptsOld (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool)
    (t : ℕ) (m : Meta P.D.toTM.Q) (C : RawCircuit) :=
  required (invariantOfCode (k:=2) P.D P.w C) t m (carriedBit k s) k.2.2.1 k.2.2.2

def tests (P : Packet) (C : RawCircuit) (r : Bits) := clears P.D P.w P.d P.cfg P.state C r

def incompatible (P : Packet) (k : QuantOrigin.Key P.D.toTM) (s : Bool)
    (t : ℕ) (m : Meta P.D.toTM.Q) (z y : Bits) :=
  y∈rows P ∧
  ∀ G : RawCircuit, acceptsOld P k s t m G → ¬(tests P G z ∧ tests P G y)

theorem paid_old (f : frame P k s C z t m) : acceptsOld P k s t m C := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := f
  have eq : invariantOfCode (k:=2) P.D P.w C=reader P id (Raw.labels (width P.w) C) := by
    funext t m a v
    exact (Raw.observe (C:=C) (fixed (raw:=P.D) (w:=P.w) (t:=t) m a v)).symm
  rw [acceptsOld,eq]
  exact h

theorem partner (codec : Stop.Codec P) (f : frame P k s C z t m) :
    ∃ y, incompatible P k s t m z y := by
  let a := target m.workHead
  let v := payload k s
  let q := Staged.after P m v
  let ink := Staged.contents P m a v
  obtain ⟨_,d,u,stop,_,_,_,one⟩ := f
  have bound := Stop.closureBound (P:=P) d
  obtain ⟨y,l,p⟩ := Stop.spelling codec (t+1) q a ink bound
  refine ⟨y,l,fun G old => ?_⟩
  rintro ⟨first,second⟩
  let R := invariantOfCode (k:=2) P.D P.w G
  have prior : NativeJoin.prior R t m a v=true := enough old
  rw [tests,clears,testTrialBits_valid _ _ _ _ _ _ _ _ d] at first
  have seen : R (t+1) q a ink=true := (Stop.transition P R t m a v).mp first u prior
  have danger : dangerB a ink=true := (dangerB_correct _ _).mpr ⟨0,rfl,one⟩
  have time : Stop.clip P.w (t+1)≤P.d := (Stop.clipLe _ _).trans (Nat.succ_le_of_lt u.1)
  have active : Stop.clip P.w (t+1)≤P.d ∧
      (Stop.project P.w q).state=P.D.toTM.qhalt ∧ distinctB a=true ∧ dangerB a ink=true :=
    ⟨time,stop,u.2.2.1,danger⟩
  rw [tests,clears,testTrialBits_valid _ _ _ _ _ _ _ _ p] at second
  simp only [testTrial,ite_eq_left active] at second
  change (!Binary.observe G (query P.D P.w (Stop.clip P.w (t+1)) (Stop.project P.w q) a ink))=true at second
  change Binary.observe G (query P.D P.w (t+1) q a ink)=true at seen
  rw [Stop.sameQuery,seen] at second
  contradiction

/-- If a local task is missed, the ordered targets are exactly
OUT[1], WORK[workHead]. The retained raw prefix is the whole
native tag, time, state and three head coordinates. -/
theorem normalize_pair (codec : Stop.Codec P) {r : Bits} (bad : Side.failAt P k s C r) :
    ∃ z y j m, z.take (2+5*P.w)=r.take (2+5*P.w) ∧ frame P k s C z j m ∧
      acceptsOld P k s j m C ∧ incompatible P k s j m z y ∧ ¬(tests P C z ∧ tests P C y) := by
  obtain ⟨z,j,m,e,f⟩ := normalize codec bad
  obtain ⟨y,g⟩ := partner codec f
  exact ⟨z,y,j,m,e,f,paid_old f,g,g.2 C (paid_old f)⟩

end
end CoastlineQ.Quant.Canonical
#print axioms CoastlineQ.Quant.Canonical.partner
#print axioms CoastlineQ.Quant.Canonical.normalize_pair
