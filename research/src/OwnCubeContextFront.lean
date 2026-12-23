import OwnCubeContextDiagonal
import OwnCubeTraceHead

/-! The truth of a single, concrete successor query decides
whether repetition of a particular single-fault record succeeds.
Once that query is true, every later actual single-fault record
also succeeds under repetition. The implication concerns row
acceptance, and makes no monotonicity claim about gate counts. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Pinned (GoodAt)
open Quant
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {ι : Type} {f : Rule ι} {P : Packet} {n t k l : ℕ} {A : TM k}
    {r s : Bits} {T : Finset Bits} {C D G : RawCircuit}

def Passes (P : Packet) (f : Rule ι) (C : RawCircuit) :=
  ∀ z, GoodAt P (diagonal P f C) z

def Cheap (P : Packet) (n : ℕ) (f : Rule ι) (C : RawCircuit) :=
  ∃ G : RawCircuit, G.encode.length≤n^3 ∧ inv P G=diagonal P f C

def Positive (P : Packet) (f : Rule ι) (r : Bits) :=
  ∃ t m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure t m a v) ∧
    sectionAt P f (zero ι) (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true

theorem rise (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (actual : Bare.RealAt A l t r) (one : Fault (Shore.page A l) C.encode r)
    (price : C.WellFormed (width (Select.packet A l).w)) :
    Passes (Select.packet A l) f C ↔ Positive (Select.packet A l) f r := by
  let P := Select.packet A l
  have no := Chrono.miss actual one
  obtain ⟨u,y,path,step,dec⟩ := actual
  have label : decodeTrialBits (k:=2) P.w P.state r =
      some (.closure t (viewMeta u) (Slice.heads (viewMeta y)) (Slice.fields u y)) := dec
  obtain ⟨active,_,off⟩ := no.at_time _ _ _ label
  constructor
  · intro all
    have yes := all r
    have prev := Mix.old_real (G:=diagonal P f C) (Select.codec A l) (Select.space A l)
      all path step dec active.1
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ label,Stop.transition] at yes
    have after := yes active prev
    rw [sections,off,ite_eq_right Bool.false_ne_true] at after
    exact ⟨_,_,_,_,label,after⟩
  rintro ⟨u',m,a,v,h,accepted⟩ z
  have eq := Option.some.inj (h.symm.trans label)
  cases eq
  by_cases hit : z=r
  · subst z
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ label,Stop.transition]
    intro _ _
    rw [sections,off,ite_eq_right Bool.false_ne_true]
    exact accepted
  exact law (fun _ => C) (fun _ => ⟨price,one.1⟩) z (fun _ => no.others _ hit)

theorem next (big : 4096≤(Shore.page A l).length)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (left : Bare.RealAt A l t r) (leftOne : Fault (Shore.page A l) C.encode r)
    (leftOK : C.WellFormed (width (Select.packet A l).w))
    (right : Bare.RealAt A l n s) (rightOne : Fault (Shore.page A l) D.encode s)
    (rightOK : D.WellFormed (width (Select.packet A l).w)) (earlier : t<n)
    (bit : Positive (Select.packet A l) f r) :
    Passes (Select.packet A l) f D ∧ Positive (Select.packet A l) f s := by
  have h := (rise law left leftOne leftOK).mpr bit
  have later := replace (C:=fun _ => C) big law (fun _ => left) (fun _ => leftOne)
    h right rightOne rightOK (fun _ => earlier)
  exact ⟨later,(rise law right rightOne rightOK).mp later⟩

theorem no_discount (own : Shore.real A l)
    (fixed : Passes (Select.packet A l) f D) :
    ¬Cheap (Select.packet A l) (Shore.page A l).length f D := by
  rintro ⟨G,len,eq⟩
  exact len.not_gt (price own fixed eq)

def copyTrace (P : Packet) (ι : Type) : Rule ι :=
  fun w _ => snapshot P.D P.w P.cfg w

theorem unlimited (own : Shore.real A l) (ι : Type) :
    let P := Select.packet A l
    Reliable P (Shore.page A l).length (copyTrace P ι) ∧
    (∀ C : ι → RawCircuit, ∀ r, GoodAt P (mix P (copyTrace P ι) C) r) ∧
    (∀ D, Passes P (copyTrace P ι) D ∧
      ¬Cheap P (Shore.page A l).length (copyTrace P ι) D) := by
  let P := Select.packet A l
  have full (C : ι → RawCircuit) (r : Bits) :
      GoodAt P (mix P (copyTrace P ι) C) r :=
    reference (Shore.negative own) P.state r
  exact ⟨fun C _ r _ => full C r,full,fun D =>
    ⟨full (fun _ => D),no_discount own (full (fun _ => D))⟩⟩

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.rise
#print axioms CoastlineQ.Own.Cube.Context.next
#print axioms CoastlineQ.Own.Cube.Context.unlimited
