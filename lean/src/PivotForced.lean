import PivotValid
import PivotSelect

/-! A single genuine gate table for every longest-prefix contender.
It accepts both old address orders and rejects one fixed successor,
even though neither old query occurs on the negative trajectory. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Tickets (two)
open CoastlineQ.NativeJoin (prior_at heads_available Old heads letters)
open Verdict (pack rule)
open scoped Classical
noncomputable section
variable {k pad j t H : ℕ} {D : TM k} {P : Packet} {r y c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}

def bit (P : Packet) (C : RawCircuit) := invariantOfCode (k:=2) P.D P.w C
def left (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (v : Old) :=
  query P.D P.w t m (heads m) (letters (v (.inr false)) (v (.inr true)))
def right (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (v : Old) :=
  query P.D P.w t m (Tickets.target m.workHead) (two (v (.inr true)) (v (.inr false)))
def post (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) :=
  query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v)

def values (P : Packet) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) (C : RawCircuit) :=
  C.WellFormed (Coast.Native.width P.w) ∧ C.eval? (left P t m v)=some true ∧
    C.eval? (right P t m v)=some true ∧ C.eval? (post P t m a v)=some false
theorem wf {x : Bits} {w : ℕ} (l : x.length=w) (h : (C.eval? x).getD false=true) :
    C.WellFormed w ∧ C.eval? x=some true := by
  rw [←l,←RawCircuit.eval?_isSome_iff_internal]
  cases e : C.eval? x with
  | none => rw [e] at h;contradiction
  | some b => rw [e] at h;exact ⟨rfl,congrArg some h⟩

theorem old_values
    (dec : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (s : Staged.active P t m a v) (one : m.outHead=1)
    (bad : dangerB a (Staged.contents P m a v)=true)
    (u : ¬clears P.D P.w P.d P.cfg P.state C r) :
    values P t m a v C := by
  rw [clears,testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition P] at u
  push Not at u
  obtain ⟨_,prev,miss⟩ := u
  have x := heads_available prev
  obtain ⟨i,slot,_⟩ := (dangerB_correct _ _).mp bad
  have z : v (.inl i)=v (.inr true) :=
    ((consistentB_correct _ _).mp s.2.2.2) _ _ (by simp only [extendAddr,slot,one])
  have y := (CoastlineQ.Quant.Tickets.extract prev slot).1
  rw [z] at y
  have l : (left P t m v).length=Coast.Native.width P.w := fixed _ _ _
  have p : (right P t m v).length=Coast.Native.width P.w := fixed _ _ _
  have q : (post P t m a v).length=Coast.Native.width P.w := fixed _ _ _
  obtain ⟨w,e⟩ := wf (C:=C) l x
  refine ⟨w,e,(wf (C:=C) p y).2,?_⟩
  have ok : (C.eval? (post P t m a v)).isSome=true :=
    (RawCircuit.eval?_isSome_iff_internal _ _).mpr (q.symm ▸ w)
  change (C.eval? (post P t m a v)).getD false≠true at miss
  cases h : C.eval? (post P t m a v) with
  | none => rw [h] at ok;contradiction
  | some b =>
    rw [h] at miss
    exact congrArg some (Bool.eq_false_iff.mpr miss)

end
end KnotRoundTrip.Next.Shore.Pivot
