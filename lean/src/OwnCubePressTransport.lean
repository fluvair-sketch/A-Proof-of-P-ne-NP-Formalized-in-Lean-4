import OwnCubePressOrbit

/-! Existential suppression is exactly the least closure of the
supported failure labels under the real reply. Pinning the same
initial condition and transporting it alongside the run instead
recovers its value at every common clock time. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open Feedback.Native (defend)
namespace Orbit
variable {m : Machines} {p x y c d : Bits}

def seen (m : Machines) (p x y c d : Bits) (F : Bool → Prop) (t : ℕ) (v : Bits) :=
  ∃ b, F b ∧ (move m p x y)^[t] (defend m.R.fn p (label c d b))=v

def follows (m : Machines) (p x y c d : Bits) (F : Bool → Prop) (t : ℕ) :=
  seen m p x y c d F t ((move m p x y)^[t] (defend m.R.fn p d))

def Closed (m : Machines) (p x y c d : Bits) (F : Bool → Prop) (C : Bits → Prop) :=
  (∀ b, F b → C (defend m.R.fn p (label c d b))) ∧
  (∀ v, C v → C (move m p x y v))

variable (h : Pair m p x y c d) (F : Bool → Prop)
include h

theorem even (t : ℕ) (a : Bool) :
    seen m p x y c d F (2*t) (label x y a) ↔ F a := by
  constructor
  · rintro ⟨b,on,eq⟩
    rw [(h.answer b).2,(h.repeated b _).1] at eq
    exact (separate h.distinct eq) ▸ on
  intro on
  exact ⟨a,on,by rw [(h.answer a).2,(h.repeated a _).1]⟩

theorem odd (t : ℕ) (a : Bool) :
    seen m p x y c d F (2*t+1) (label x y a) ↔ F (!a) := by
  constructor
  · rintro ⟨b,on,eq⟩
    rw [(h.answer b).2,(h.repeated b _).2] at eq
    rw [←separate h.distinct eq,Bool.not_not]
    exact on
  intro on
  exact ⟨!a,on,by rw [(h.answer (!a)).2,(h.repeated (!a) _).2,Bool.not_not]⟩

theorem aligned (t : ℕ) : follows m p x y c d F t ↔ F false := by
  unfold follows
  have start : defend m.R.fn p d=label x y false := (h.answer false).2
  rw [start]
  rcases Nat.mod_two_eq_zero_or_one t with eq|eq
  · rw [show t=2*(t/2) by omega,(h.repeated false _).1,even h]
  rw [show t=2*(t/2)+1 by omega,(h.repeated false _).2,odd h];rfl

theorem all_times (a : Bool) :
    (∃ t, seen m p x y c d F t (label x y a)) ↔ suppress F a := by
  constructor
  · rintro ⟨_,b,on,_⟩;exact ⟨b,on⟩
  rintro ⟨b,on⟩
  by_cases same : b=a
  · exact ⟨0,(even h F 0 a).mpr (same ▸ on)⟩
  have alt : b= !a := by cases a <;> cases b <;> simp_all
  exact ⟨1,(odd h F 0 a).mpr (alt ▸ on)⟩

theorem least (a : Bool) :
    suppress F a ↔ ∀ C, Closed m p x y c d F C → C (label x y a) := by
  constructor
  · intro supp C rule
    obtain ⟨t,b,on,last⟩ := (all_times h F a).mpr supp
    rw [←last]
    clear last
    induction t with
    | zero => exact rule.1 b on
    | succ t ih =>
      rw [Function.iterate_succ_apply'];exact rule.2 _ ih
  intro every
  exact every (fun _ => ∃ b, F b) ⟨fun b on => ⟨b,on⟩,fun _ seen => seen⟩

theorem alternative (C : Bits → Prop) (retain : ∀ b, F b → C (defend m.R.fn p (label c d b)))
    (active : F true) :
    C (defend m.R.fn p d) ∨
      (C (defend m.R.fn p c) ∧ ¬C (move m p x y (defend m.R.fn p c))) := by
  have on : C (defend m.R.fn p c) := retain true active
  have back : move m p x y (defend m.R.fn p c)=defend m.R.fn p d :=
    (congrArg (move m p x y) (h.answer true).2).trans
      ((h.step true).trans (h.answer false).2.symm)
  rw [back];tauto

end Orbit

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.even
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.odd
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.aligned
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.all_times
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.least
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.alternative
