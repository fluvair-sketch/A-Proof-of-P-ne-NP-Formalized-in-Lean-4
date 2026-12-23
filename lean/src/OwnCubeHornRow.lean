import OwnCubeHornRowData
import OwnSelectProofCode
import FeedbackList

/-! One physical implication on every original self-page. The first
two keys differ in a tape tag. The third starts with time one. -/
namespace CoastlineQ.Own.Cube.HornRow
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native
open Quant
open Menu.Row (heads values old)
noncomputable section

variable {P : Packet} {k : ℕ}

private theorem first_gate (P : Packet) (codec : Stop.Codec P)
    (room : ∃ n, metaAtMost n (viewMeta P.cfg) ∧ n+P.d < 2^P.w)
    (time : 0 < P.d) (live : P.cfg.state ≠ P.D.toTM.qhalt) : Nonempty (Gate P) := by
  let m := viewMeta P.cfg
  let x := (P.cfg.work 0).read
  let y := P.cfg.output.read
  obtain ⟨n,⟨i,w,o⟩,space⟩ := room
  have fit : NativeFits P.w 0 m (heads m true) := by
    have small : n < 2^P.w := by omega
    refine ⟨Nat.two_pow_pos _,i.trans_lt small,w.trans_lt small,o.trans_lt small,fun j => ?_⟩
    fin_cases j
    · exact Nat.le_sub_one_of_lt (o.trans_lt small)
    exact Nat.le_sub_one_of_lt (w.trans_lt small)
  obtain ⟨r,len,dec⟩ := Stop.spell codec (old x y true) fit
  exact ⟨⟨r,m,x,y,rfl,rfl,rfl,len,dec,time,live,
    (distinctB_correct _).mpr (Menu.Row.different m true),
    (consistentB_correct _ _).mpr (Menu.Row.consistent m x y true)⟩⟩

theorem make (A : TM k) (i : ℕ) : Nonempty (Gate (Select.packet A i)) := by
  apply first_gate _ (Select.codec A i) (Select.space A i)
  · exact Nat.two_pow_pos _
  exact (entry A i).2.2.2.2

namespace Gate
variable (g : Gate P)

theorem observed (j : Fin 2 ⊕ Bool) :
    old g.x g.y true j = viewCell P.cfg (extendAddr g.m (heads g.m true) j) := by
  rw [g.start,g.work,g.out]
  rcases j with j|b
  · fin_cases j <;> rfl
  cases b <;> rfl

/-- The successor is a read of the same two writable cells after the
actual first transition, even when the new heads have moved. -/
theorem successor : ∃ z, P.D.toTM.step P.cfg = some z ∧
    Staged.after P g.m (old g.x g.y true) = viewMeta z ∧
    ∀ j, Staged.contents P g.m (heads g.m true) (old g.x g.y true) j =
      viewCell z (heads g.m true j) := by
  have live : P.cfg.state ≠ P.D.toTM.qhalt := by
    have h := g.active.2.1
    rw [g.start] at h
    exact h
  have step : ∃ z, P.D.toTM.step P.cfg=some z := by
    rw [TM.step,ite_eq_right live]
    exact ⟨_,rfl⟩
  obtain ⟨z,move⟩ := step
  obtain ⟨_,header,cell⟩ := exactLocalStep move rfl
  refine ⟨z,move,?_,fun j => ?_⟩
  · rw [g.start,g.work,g.out]
    exact header.symm
  rw [Staged.contents,g.observed (.inl j),g.start,g.work,g.out]
  exact (cell _).symm

private theorem later {m n : Meta P.D.toTM.Q} {a b : Addr} {v u : Ink} (pos : 0<P.w) :
    query P.D P.w 0 m a v ≠ query P.D P.w 1 n b u := by
  intro eq
  rw [Coast.Native.format,Coast.Native.format,typedInvHeader,typedInvHeader] at eq
  simp only [List.append_assoc] at eq
  have stamp := (Coast.Native.two (by rw [Nat.length_toBits,Nat.length_toBits]) eq).1
  exact Nat.zero_ne_one (faithful (Nat.two_pow_pos _) (Nat.one_lt_two_pow pos.ne') stamp)

theorem distinct_of_pos (pos : 0<P.w) :
    g.key1 ≠ g.key2 ∧ g.key1 ≠ g.key3 ∧ g.key2 ≠ g.key3 := by
  refine ⟨?_,later (P:=P) pos,later (P:=P) pos⟩
  intro eq
  rw [key1,key2,Coast.Native.format,Coast.Native.format] at eq
  simp only [List.append_assoc] at eq
  have a := List.append_cancel_left eq
  exact Bool.false_ne_true (List.cons.inj a).1

variable {A : TM k} {i : ℕ}

theorem distinct (g : Gate (Select.packet A i)) :
    g.key1 ≠ g.key2 ∧ g.key1 ≠ g.key3 ∧ g.key2 ≠ g.key3 :=
  g.distinct_of_pos (Nat.zero_lt_of_lt (Select.codec A i).fit)

theorem width_eq (g : Gate (Select.packet A i)) :
    g.word.length = Shore.width (Shore.page A i) :=
  g.len.trans (Shore.packet_length A i).symm

theorem raw (g : Gate (Select.packet A i)) (C : RawCircuit) :
    Shore.rawTest (Shore.page A i) C.encode g.word = [true] ↔
      (g.eval1 (inv (Select.packet A i) C) = true ∧ g.eval2 (inv (Select.packet A i) C) = true →
        g.next (inv (Select.packet A i) C) = true) := by
  rw [Shore.worker]
  refine Iff.trans ?_ (g.iff_pass _)
  exact ⟨fun h => (List.cons.inj h).1,fun h => congrArg (fun b => [b]) h⟩

theorem demand_iff (g : Gate (Select.packet A i)) (C : RawCircuit) :
    Feedback.Native.demand (Shore.page A i) C.encode g.word ↔
      (g.eval1 (inv (Select.packet A i) C) = true ∧ g.eval2 (inv (Select.packet A i) C) = true →
        g.next (inv (Select.packet A i) C) = true) := by
  have valid : Shore.page A i ∈ Shore.dom := NativeSafety.uniformCompactDomain_own A i
  rw [Feedback.Native.demand,Shore.applies,and_iff_right valid,g.raw]

end Gate
end
end CoastlineQ.Own.Cube.HornRow
#print axioms CoastlineQ.Own.Cube.HornRow.make
#print axioms CoastlineQ.Own.Cube.HornRow.Gate.successor
#print axioms CoastlineQ.Own.Cube.HornRow.Gate.distinct
#print axioms CoastlineQ.Own.Cube.HornRow.Gate.raw
#print axioms CoastlineQ.Own.Cube.HornRow.Gate.demand_iff
