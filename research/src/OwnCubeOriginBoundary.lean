import OwnCubeOriginIndex

/-! First crossing of a boundary by a deterministic machine.
A state contains control, both head and tape information, and
the complete output tape. No time or space bound on it is assumed. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Needle (Probe)
namespace History
variable {σ Y : Type} {P : Probe σ Y} {x y : Bits} {a b : Y} {s t u v l : ℕ}

def Before (P : Probe σ Y) (x : Bits) (l t : ℕ) :=
  ∀ j<t, P.answer x j=none → P.ask (P.state x j)<l

def First (P : Probe σ Y) (x : Bits) (l t : ℕ) :=
  Before P x l t ∧ P.answer x t=none ∧ l≤P.ask (P.state x t)

theorem same_until (hold : Before P x l t) (agree : ∀ j<l, x[j]?=y[j]?) :
    P.state x t=P.state y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have state := ih (fun j h => hold j (h.trans (Nat.lt_succ_self t)))
    rw [Probe.state,Probe.state,←state]
    rw [Probe.step,Probe.step]
    cases reply : P.out (P.state x t) with
    | some => rfl
    | none =>
      have le := hold t (Nat.lt_succ_self _) reply
      rw [agree _ le]

theorem same_first (h : First P x l t) (agree : ∀ j<l, x[j]?=y[j]?) :
    First P y l t ∧ P.state x t=P.state y t := by
  have e := same_until h.1 agree
  refine ⟨⟨fun j lt read => ?_,by rw [Probe.answer,←e];exact h.2.1,by rw [←e];exact h.2.2⟩,e⟩
  have eq := same_until (P:=P) (t:=j) (fun i hi => h.1 i (hi.trans lt)) agree
  rw [Probe.answer,←eq] at read
  rw [←eq]
  exact h.1 j lt read

theorem first_exists (agree : ∀ j<l, x[j]?=y[j]?)
    (left : P.answer x u=some a) (right : P.answer y v=some b) (ne : a≠b) :
    ∃ t, First P x l t := by
  have crossed : ∃ t, P.answer x t=none ∧ l≤P.ask (P.state x t) := by
    by_contra none
    have hold : Before P x l u := fun i _ free =>
      lt_of_not_ge fun high => none ⟨i,free,high⟩
    have reached : P.answer y u=some a := by
      rw [Probe.answer,←same_until hold agree];exact left
    exact ne (Option.some.inj ((P.frozen reached (le_max_left u v)).symm.trans
      (P.frozen right (le_max_right u v))))
  exact ⟨Nat.find crossed,
    fun j lt live => lt_of_not_ge fun high => Nat.find_min crossed lt ⟨live,high⟩,
    Nat.find_spec crossed⟩

theorem distinguish (state : P.state x s=P.state y t)
    (left : P.answer x u=some a) (right : P.answer y v=some b) (ne : a≠b) :
    ∃ i, P.state x (s+i)=P.state y (t+i) ∧ P.answer x (s+i)=none ∧
      x[P.ask (P.state x (s+i))]?≠y[P.ask (P.state x (s+i))]? := by
  by_contra missing
  have follow (i : ℕ) : P.state x (s+i)=P.state y (t+i) := by
    induction i with
    | zero => exact state
    | succ i ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,Probe.state,Probe.state,←ih,Probe.step,Probe.step]
      cases hit : P.out (P.state x (s+i)) with
      | some => rfl
      | none =>
        have same : x[P.ask (P.state x (s+i))]?=y[P.ask (P.state x (s+i))]? :=
          Classical.byContradiction fun diff => missing ⟨i,ih,hit,diff⟩
        rw [same]
  have first := P.frozen left (show u≤s+(u+v) by omega)
  have last := P.frozen right (show v≤t+(u+v) by omega)
  rw [Probe.answer,follow] at first
  exact ne (Option.some.inj (first.symm.trans last))

theorem back (h : First P x l s) (e : P.state x s=P.state y t)
    (agree : ∀ j, l≤j → x[j]?=y[j]?)
    (left : P.answer x u=some a) (right : P.answer y v=some b) (ne : a≠b) :
    ∃ i, 0 < i ∧ s+i<u ∧ t+i<v ∧ P.state x (s+i)=P.state y (t+i) ∧
      P.answer x (s+i)=none ∧ P.ask (P.state x (s+i))<l ∧
      x[P.ask (P.state x (s+i))]?≠y[P.ask (P.state x (s+i))]? := by
  obtain ⟨i,same,live,diff⟩ := distinguish e left right ne
  have low := lt_of_not_ge (show ¬l≤P.ask (P.state x (s+i)) from fun hi => diff (agree _ hi))
  have other : P.answer y (t+i)=none := by rw [Probe.answer,←same];exact live
  refine ⟨i,?_,?_,?_,same,live,low,diff⟩
  · cases i
    · exact (h.2.2.not_gt low).elim
    exact Nat.succ_pos _
  · exact lt_of_not_ge fun ge => by rw [P.frozen left ge] at live;contradiction
  exact lt_of_not_ge fun ge => by rw [P.frozen right ge] at other;contradiction

end History

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.History.same_first
#print axioms CoastlineQ.Own.Cube.OriginCut.History.first_exists
#print axioms CoastlineQ.Own.Cube.OriginCut.History.back
