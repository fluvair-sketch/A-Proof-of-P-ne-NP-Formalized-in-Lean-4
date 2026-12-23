import ExitEmbed
import QuantRaw

/-! A counterfactual invariant for both native slots, with no
assumptions about the correctness of the source decider. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

def num : Writable → ℕ
  | .work i | .out i => i
def marker (w : ℕ) (a : Writable) (g : Γ) :=
  g=Γ.start → Nat.toBits w (num a)=Nat.toBits w 0
def keep (P : Packet) (F : Rule P.D.toTM) (m : Meta P.D.toTM.Q) (a : Loc) (v : Ink) :=
  F.valid m.state ∧ (F.armed m.state → Nat.toBits P.w m.outHead=Nat.toBits P.w 1) ∧
  ∀ i, marker P.w (a i) (v i)
def implements (P : Packet) (F : Rule P.D.toTM) (S : Finset Bits) :=
  ∀ t m a v, reader P id S t m a v=true ↔ keep P F m a v
def entry (P : Packet) (F : Rule P.D.toTM) :=
  F.valid P.cfg.state ∧ ¬F.armed P.cfg.state ∧
    ∀ x, viewCell P.cfg x=Γ.start → num x=0

theorem stable (M : TM 1) (g : ℕ → Γ) (m : Meta M.Q) (wr wo : Γ) (a : Writable) (v : Γ)
    (p : marker w a v) : marker w a (nextCell M g m wr wo a v) := by
  intro h
  apply p
  cases a <;> simp only [nextCell] at h <;> split at h
  all_goals first | exact h | exact False.elim (Γw.toΓ_ne_start _ h)

theorem width_out {m : Meta P.D.toTM.Q} {a : Loc} {v : Old}
    (e : decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v)) : m.outHead<2^P.w := by
  rw [(closure_decoded_original_fields _ _ _ _ _ _ e).2.2.2.2.1,readNatField]
  exact (Nat.fromBits_lt_pow_length _).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

variable {S : Finset Bits} {m : Meta P.D.toTM.Q} {a : Loc} {v : Old}
theorem read_heads (h : implements P F S) (p : prior (reader P id S) t m a v=true)
    (l : m.outHead<2^P.w) :
    F.valid m.state ∧ (F.armed m.state → Nat.toBits P.w m.outHead=Nat.toBits P.w 1) ∧
    (v (.inr true)=Γ.start → m.outHead=0) := by
  obtain ⟨u,g,f⟩ := (h _ _ _ _).mp (heads_available p)
  exact ⟨u,g,fun s => Coast.Native.faithful l (Nat.two_pow_pos _) (f 1 s)⟩

theorem next (h : implements P F S) (p : prior (reader P id S) t m a v=true)
    (l : m.outHead<2^P.w) (k : distinctB a=true)
    (u : (Staged.after P m v).state≠P.D.toTM.qhalt) :
    keep P F (Staged.after P m v) a (Staged.contents P m a v) := by
  obtain ⟨legal,_,origin⟩ := read_heads h p l
  obtain ⟨ok,flag⟩ := (F.move _ legal (P.cfg.input.cells m.inputHead)
    (v (.inr false)) (v (.inr true))).1 u
  refine ⟨ok,fun b => ?_,fun i => ?_⟩
  · have start := flag b
    have step := (P.D.toTM.δ_right_of_start m.state (P.cfg.input.cells m.inputHead)
      (fun _ => v (.inr false)) (v (.inr true))).2.2 start
    change Nat.toBits P.w (moveIndex m.outHead _) = _
    rw [step,origin start];rfl
  have r := prior_at p Sum.inl (fun _ _ p => p) ((distinctB_correct _).mp k)
  have old := ((h _ _ _ _).mp r).2.2 i
  exact stable _ _ _ _ _ _ _ old

theorem internal (h : implements P F S) (init : entry P F) : Stop.inductiveOn P id S := by
  intro r g
  rw [CoastlineQ.Quant.same]
  have l := g.2
  unfold Stop.interior at l
  unfold testTrialBits
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [d] at l
    cases z with
    | forbid => exact l.elim
    | initial a =>
      simp only [testTrial]
      split
      · apply (h _ _ _ _).mpr
        exact ⟨init.1,fun p => (init.2.1 p).elim,fun i p => congrArg (Nat.toBits _) (init.2.2 _ p)⟩
      rfl
    | closure j m a v =>
      rw [Stop.transition]
      exact fun f p => (h _ _ _ _).mpr (next h p (width_out d) f.2.2.1 l)

end
end KnotRoundTrip.Next.Shore.Verdict
