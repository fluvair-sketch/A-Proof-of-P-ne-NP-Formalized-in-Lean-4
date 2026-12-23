import OwnMaintain
import OwnMachine
import OwnPrint

/-! The raw checkpoint and the exact projected word used by both filters. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)
abbrev packet (x : Qualified A) := Scale.atPacket (family A) x
abbrev length (x : Qualified A) := Scale.n (family A) x

theorem mark {T : Tape} (h : T.StartInvariant) (i : ℕ) :
    T.cells i=Γ.start ↔ i=0 := by
  cases i with
  | zero => exact iff_of_true h.1 rfl
  | succ j => exact iff_of_false (h.2 _ (Nat.succ_pos j)) (Nat.succ_ne_zero j)

theorem start (x : Qualified A) : startOK (packet A x) := by
  let y := Shore.suffix x.val
  let m := nativePackedCompilerTM A
  let input := encodeDesc m.descOfTM ++ y
  have h := reachesIn_startInvariant (rawCompiler_checkpoint_run A y)
    (Tape.StartInvariant.init_ofBool input) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil
  intro u
  cases u with
  | work i => exact mark (h.2.1 0) i
  | out i => exact mark h.2.2 i

variable {P : Packet} {Z : Zones P.D.toTM} {b : Bool} {n : ℕ}
abbrev inv (P : Packet) (C : RawCircuit) := invariantOfCode (k:=2) P.D P.w C
theorem read_back (P : Packet) (C : RawCircuit) :
    reader P id (Raw.labels (width P.w) C) = inv P C := by
  funext t m a v
  exact Raw.observe (C:=C) (fixed (raw:=P.D) (w:=P.w) (t:=t) m a v)

theorem inner (P : Packet) (C : RawCircuit) :
    Stop.inductiveOn P id (Raw.labels (width P.w) C) ↔ closed P (inv P C) := by
  unfold Stop.inductiveOn closed
  simp only [Quant.same,read_back]

theorem print_filter
    (h : Early.Tests P.D P.w n (fun _ m a v => Hold Z b m a v)) :
    ∃ R : RawCircuit, R.WellFormed (width P.w) ∧ R.length≤n ∧ measured P Z b (inv P R) := by
  obtain ⟨G,shape,cost,value⟩ := h
  obtain ⟨wf,size,eval⟩ := Raw.render (width P.w) G (by unfold width;omega) shape
  refine ⟨_,wf,size.trans_le cost,fun t m a v bound => ?_⟩
  have clip (i : ℕ) : Stop.clip P.w i<2^P.w := by
    rw [Stop.clip,Nat.fromBits_toBits_mod];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have fit : NativeFits P.w (Stop.clip P.w t) (Stop.project P.w m) a :=
    ⟨clip t,clip _,clip _,clip _,bound⟩
  change Binary.observe _ (query P.D P.w t m a v)=true ↔ _
  rw [eval _ (fixed _ _ _),←Stop.sameQuery P.D P.w t m a v]
  exact value _ _ _ _ fit

theorem cheap_filter (b : Bool) :
    ∃ k, ∀ x : Qualified A,
      ∃ R : RawCircuit, R.WellFormed (width (packet A x).w) ∧
        R.length≤k*((packet A x).w+1) ∧ measured (packet A x) (zones A) b (inv (packet A x) R) := by
  obtain ⟨k,h⟩ := filter_linear (machine A) (zones A) b
  exact ⟨k,fun x => print_filter (P:=packet A x) (h _ (legal A x).1.fit)⟩

end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.start
#print axioms CoastlineQ.Own.inner
#print axioms CoastlineQ.Own.cheap_filter
