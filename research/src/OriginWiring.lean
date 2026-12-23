import OriginRepair
import OwnFieldsRaw
import OwnBatch

/-! Read a raw DAG on any list of already supplied pins. Each original gate is copied exactly once. The wire predicates hold simultaneously for all fitted inputs. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open NativeJoin (pin stores from_pool push original_bit)
open Bus (Inputs Has More Calc)
variable {X : Type} {I : Inputs X} {C R : RawCircuit} {w : ℕ} {F : X → Bits}

def line (F : X → Bits) (i : ℕ) : X → Prop := fun x => (F x)[i]?=some true
structure Wired (I : Inputs X) (C : RawCircuit) (w : ℕ) (F : X → Bits) : Prop where
  len : ∀ x, (F x).length=w
  bits : ∀ i<w, Has I C (line F i)

theorem Wired.later (a : Wired I C w F) (m : More I C R h) : Wired I R w F :=
  ⟨a.len,fun i s => m.keep (a.bits i s)⟩
theorem Wired.cat {G : X → Bits} (a : Wired I C w F) (b : Wired I C k G) :
    Wired I C (w+k) (fun x => F x ++ G x) := by
  refine ⟨by simp [a.len,b.len],fun i l => ?_⟩
  by_cases u : i<w
  · apply (a.bits _ u).change
    intro x
    simp only [line,List.getElem?_append_left (show i<(F x).length by rw [a.len];exact u)]
  apply (b.bits (i-w) (by omega)).change
  intro x
  simp only [line,List.getElem?_append_right (show (F x).length ≤ i by rw [a.len]; omega),a.len]

theorem origin (top : C.TopologicallyWellFormed I.w) : Wired I C I.w I.bits := by
  refine ⟨I.size,fun i u => Bus.input top u ?_⟩
  intro x
  have h : i < (I.bits x).length := by rw [I.size];exact u
  simp [line,h]

theorem Wired.piece {off : ℕ} (top : C.TopologicallyWellFormed I.w)
    (loc : Bus.Block I off F) (sz : ∀ x, (F x).length=w) (b : off+w≤I.w) :
    Wired I C w F := by
  refine ⟨sz,fun i v => Bus.slice (i:=i) top loc (by omega) ?_⟩
  intro x
  have l : i<(F x).length := by rw [sz];exact v
  simp [line,l]

theorem constants (I : Inputs X) (C : RawCircuit) (s : Bits) :
    ∀ i<s.length, Calc I C 1 (line (fun _ => s) i) := fun i _ =>
  Bus.constant I C (s[i]?=some true)

theorem pin_value {i : ℕ} {b : Bool} (u : stores C z i b) : pin C i z=b := by
  obtain ⟨s,g,p⟩ := u
  simp [pin,g,p]

theorem last_gate {g : RawGate} (a : C.TopologicallyWellFormed w)
    (b : g.WellFormedAt (w+C.length)) (l : z.length=w) :
    let v := g.eval (pin C g.input₀ z) (pin C g.input₁ z)
    (∀ i, i<w+C.length → pin (C++[g]) i z=pin C i z) ∧
    pin (C++[g]) (w+C.length) z=v ∧ Binary.observe (C++[g]) z=v := by
  subst w
  have h := push g.op g.negated₀ g.negated₁ (from_pool a b.1) (from_pool a b.2)
  refine ⟨fun i v => pin_value (h.1 (from_pool a v)),pin_value h.2,?_⟩
  unfold Binary.observe
  rw [NativeJoin.output h.2]
  rfl

theorem dec_unit (b : Bool) {d : Decidable (b = true)} :
    @decide (b = true) d = b := Bool.eq_iff_iff.mpr decide_eq_true_iff

theorem raw_truth (g : RawGate) (a b : Bool)
    {e : Decidable (a=true)} {f : Decidable (b=true)} {d : Decidable (g.eval a b=true)} :
    (RawGate.mk g.op 0 0 g.negated₀ g.negated₁).eval
      (@decide _ e) (@decide _ f) = @decide _ d := by
  rw [dec_unit a,dec_unit b,dec_unit (g.eval a b)]
  rfl

theorem simulate (src : R.TopologicallyWellFormed w)
    (top : C.TopologicallyWellFormed I.w) (wires : Wired I C w F) :
    ∃ D, More I C D R.length ∧
      ∀ i<w+R.length, Has I D (fun x => pin R i (F x)=true) := by
  induction R using List.reverseRecOn with
  | nil =>
    refine ⟨C,More.refl I top,fun i h => ?_⟩
    have b : i<w := by simpa using h
    apply (wires.bits i b).change
    intro x
    have l := wires.len x
    have r : i<(F x).length := by omega
    simp [line,pin,RawCircuit.evalAux?,r]
  | append_singleton R g ih =>
    rw [RawCircuit.topologicallyWellFormed_append_internal,RawCircuit.topologicallyWellFormed_cons] at src
    obtain ⟨a,b,_⟩ := src
    obtain ⟨D,m,old⟩ := ih a
    have spec (x) := last_gate a b (wires.len x)
    obtain ⟨E,u,new⟩ := Bus.gate (R:=fun x => pin (R++[g]) (w+R.length) (F x)=true) m.top
      (old _ b.1) (old _ b.2) g.op g.negated₀ g.negated₁ (by
        intro x
        rw [(spec x).2.1]
        exact raw_truth g _ _)
    simp only [List.length_append,List.length_singleton]
    refine ⟨E,m.trans u,fun i h => ?_⟩
    by_cases p : i<w+R.length
    · exact (u.keep (old i p)).change (fun x => by rw [(spec x).1 i p])
    rw [show i=w+R.length by omega]
    exact new

theorem evaluate (wf : R.WellFormed w) (wires : Wired I C w F) :
    Calc I C R.length (fun x => Binary.observe R (F x)=true) := by
  intro D k u
  obtain ⟨E,m,h⟩ := simulate wf.2 u.top (wires.later u)
  refine ⟨E,m,?_⟩
  induction R using List.reverseRecOn with
  | nil => exact (wf.1 rfl).elim
  | append_singleton R g _ =>
    have a := wf.2
    rw [RawCircuit.topologicallyWellFormed_append_internal,RawCircuit.topologicallyWellFormed_cons] at a
    apply (h (w+R.length) (by simp)).change
    intro x
    have z := last_gate a.1 a.2.1 (wires.len x)
    rw [z.2.1,z.2.2]

end
end CoastlineQ.Own.Origin
