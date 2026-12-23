import QuantPaid
import QuantInvert
import CoastPacket

/-! Two original rows can be chosen BEFORE the candidate circuit.
They normalize the two values of any one-bit observable, even if
initially presented with the wrong polarity. Only one more native
row is ever needed to refute a fixed one-bit representation. -/
namespace CoastlineQ.Quant
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

structure Anchors (P : Packet) where
  initRow : Bits
  stopRow : Bits
  initQuery : Bits
  stopQuery : Bits
  initial : initRow∈rows P
  terminal : stopRow∈rows P
  initWidth : initQuery.length=width P.w
  stopWidth : stopQuery.length=width P.w
  force : ∀ F, check P.D P.w P.d P.cfg P.state F initRow=true ↔ F initQuery=true
  veto : ∀ F, check P.D P.w P.d P.cfg P.state F stopRow=true ↔ F stopQuery=false

variable {P : Packet} {N : ℕ}

theorem anchors (P : Packet) (codec : TrialCodecCovers (k:=2) 1 0 P.w P.state) :
    Nonempty (Anchors P) := by
  let a : Addr := fun i => if i=0 then .out 1 else .work 1
  let v : Ink := fun _ => Γ.one
  let m : Meta P.D.toTM.Q := ⟨P.D.toTM.qhalt,0,0,0⟩
  have bounds (i : Fin 2) : addressAtMost (1+0) (a i) := by
    fin_cases i <;> exact le_rfl
  have good : distinctB a=true := by
    apply (distinctB_correct a).mpr
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have danger : dangerB a v=true := (dangerB_correct _ _).mpr ⟨0,rfl,rfl⟩
  obtain ⟨u,l,du⟩ := codec (.initial a) bounds
  obtain ⟨y,r,dy⟩ := codec (.forbid 0 m a v) ⟨le_rfl,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,bounds⟩
  let first := query P.D P.w 0 (viewMeta P.cfg) a (fun i => viewCell P.cfg (a i))
  let last := query P.D P.w 0 m a v
  refine ⟨⟨u,y,first,last,l,r,fixed _ _ _,fixed _ _ _,?_,?_⟩⟩
  · intro F
    rw [check,testTrialBits_valid _ _ _ _ _ _ _ _ du,testTrial,ite_eq_left good];rfl
  · intro F
    rw [check,testTrialBits_valid _ _ _ _ _ _ _ _ dy]
    simp only [testTrial]
    split
    · change (!F last)=true ↔ F last=false
      cases F last <;> decide
    · rename_i no
      exact (no ⟨Nat.zero_le _,rfl,good,danger⟩).elim

def actualPacket (D : TMDesc) : Packet :=
  ⟨D,wires D,deadline D,checkpoint D,nativeTrialDecodeState D⟩

theorem actualAnchors (D : TMDesc) : Nonempty (Anchors (actualPacket D)) := by
  apply anchors
  refine trialCodecCovers_of_state_and_width (nativeTrialDecodeState D)
    (fun q : D.toTM.Q => q.val) ?_ ?_ ?_
  · intro q
    rw [nativeTrialDecodeState,dite_eq_left q.isLt]
    exact congrArg some (Fin.ext rfl)
  · intro q
    exact (Nat.le_of_lt_succ q.isLt).trans_lt (Nat.pow_lt_pow_right (by decide) (state_fits D))
  · have e := time_fits D
    change 1+0<2^wires D
    omega

theorem value_iff {α : Type} (φ : Bits → α) (b : Finset α) (x : Bits) :
    value φ b x=true ↔ φ x ∈ b := decide_eq_true_iff

namespace Anchors
variable (A : Anchors P) (φ : Bits → Bool)

def normal := ({φ A.initQuery} : Finset Bool)

theorem orient {b : Finset Bool}
    (p : yes P φ A.initRow b) (n : yes P φ A.stopRow b) :
    b=A.normal φ := by
  have u : φ A.initQuery∈b := (value_iff φ b _).mp ((A.force _).mp p)
  have v : φ A.stopQuery∉b :=
    fun e => Bool.false_ne_true (((A.veto _).mp n).symm.trans ((value_iff φ b _).mpr e))
  have ne : φ A.initQuery≠φ A.stopQuery := fun eq => v (eq ▸ u)
  ext z
  rw [normal,Finset.mem_singleton]
  constructor
  · intro h
    by_contra q
    have e : z=φ A.stopQuery := by
      cases z <;> cases i : φ A.initQuery <;> cases j : φ A.stopQuery <;>
        simp [i,j] at ne q ⊢
    exact v (e ▸ h)
  · rintro rfl;exact u

def cover := ∀ r∈rows P, ∃ b : Finset Bool,
    yes P φ A.initRow b ∧ yes P φ A.stopRow b ∧ yes P φ r b

theorem fixed : A.cover φ ↔ ∀ r∈rows P, yes P φ r (A.normal φ) := by
  constructor
  · intro h r l
    obtain ⟨b,u,v,w⟩ := h r l
    exact A.orient φ u v ▸ w
  · exact fun h r l => ⟨_,h _ A.initial,h _ A.terminal,h r l⟩

theorem equivalent : coherent P φ ↔ A.cover φ := by
  rw [coherent,Horn.solves,union]
  exact ⟨fun ⟨b,h⟩ r l => ⟨b,h _ A.initial,h _ A.terminal,h _ l⟩,
    fun h => ⟨_,(A.fixed φ).mp h⟩⟩

theorem defeat (no : ¬coherent P φ) :
    ∃ r∈rows P, ∀ b, yes P φ A.initRow b → yes P φ A.stopRow b → ¬yes P φ r b := by
  have h := mt (A.equivalent φ).mpr no
  unfold cover at h
  push Not at h
  exact h

end Anchors
end
end CoastlineQ.Quant
#print axioms CoastlineQ.Quant.actualAnchors
#print axioms CoastlineQ.Quant.Anchors.equivalent
#print axioms CoastlineQ.Quant.Anchors.defeat
