import LatticeCommon
import LatticeExtract
import CrossingBlack

/-! The same last YES rival, the same actual program, the same verified shortest short code, and the same real time work simultaneously for the entire owner block. This supplies the first row of the rectangular comparison. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

set_option maxHeartbeats 1200000 in
theorem there (M : TM j) (u : Digits m) :
    packet M u∈Cylinder.block M (length M m) := by
  let f : ℕ → Prop := fun n => packet M u∈Cylinder.block M n
  have g : f (packet M u).length := by
    unfold f packet
    exact Crossing.code_member M (List.ofFn u)
  exact Eq.mp (congrArg f (len M u)) g

variable {J F R : Word → Word} {B K C : ℕ}
structure Front (M : TM j) (m : ℕ) (J : Word → Word) (t : ℕ)
    (y : Word) (A : RawCircuit) : Prop where
  positive : y∈Shore.Q
  size : y.length=length M m
  budget : cheap M m A
  works : Crossing.Full y A.encode
  encounter : ∀ u : Digits m, Crossing.cutsAt M t (packet M u) y ∧
    J (Crossing.state M (packet M u) t)=pair y A.encode
set_option maxHeartbeats 700000 in
theorem same_offer (h : Crossing.Trial M F J R B K C (length M m) t) :
    ∃ y A, Front M m J t y A := by
  have t₀ := h.1
  let u : Digits m := fun _ => false
  have seen (w : Digits m) := h.2.2.2 (packet M w) (there M w)
  have value (w : Digits m) :=
    (seen w).2.2.2.2 t t₀.le
  let x := packet M u
  let z := J (Crossing.state M x t)
  let y := pairFst z
  have hit := (seen u).2.2.2.1
  have init := (seen u).2.2.1 t
  have good : Crossing.Full y (pairSnd z) := init.2.2.2.1
  obtain ⟨A,p⟩ := typed good
  have valid : y∈Shore.Q := hit.1.2.2.1
  have size : y.length=length M m := hit.1.1.symm.trans (len M u)
  have rate : (A.encode).length≤(length M m)^3 := by
    rw [←p]
    exact hit.2.2.1.trans_eq (congrArg (fun k => k^3) (len M u))
  refine ⟨y,A,valid,size,rate,by rw [←p];exact good,fun v => ?_⟩
  have e : J (Crossing.state M (packet M v) t)=z :=
    congrArg J ((value v).trans (value u).symm)
  have k := (seen v).2.2.2.1.1
  have r : J (Crossing.state M (packet M v) t)=pair y A.encode :=
    e.trans ((show z=pair (pairFst z) (pairSnd z) from init.1).trans (congrArg (pair y) p))
  exact ⟨(congrArg (fun a => Crossing.cutsAt M t (packet M v) (pairFst a)) e).mp k,r⟩

end Cube

end
end KnotRoundTrip.Next.OwnerRows
