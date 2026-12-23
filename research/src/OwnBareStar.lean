import OwnBarePrice
import OwnBareTarget
import OwnBareCompile

/-! A common well-formed center and a distinct one-bit neighbor
for each selected physical transition. There is no correctness
assumption on A. The proof charges the actual unary code length. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits width)
open Quant
open scoped Classical
noncomputable section

variable {j t u p : ℕ} (A : TM j) (pad : ℕ)

def rate (u p : ℕ) := 2*Plain.scaleCost (machine A) u p+overhead (machine A)
def price (u p : ℕ) := Plain.coeff (rate A u p) j

def original (C : RawCircuit) :=
  C.WellFormed (width (Select.packet A pad).w) ∧
    C.encode.length≤(Shore.page A pad).length^3

def Single (B : RawCircuit) (i h : ℕ) (C : RawCircuit) (r : Bits) :=
  original A pad C ∧ Needle.Flip C.encode B.encode h ∧
  r.length=Shore.width (Shore.page A pad) ∧
  (∀ s : Bits, Shore.rawTest (Shore.page A pad) C.encode s≠[true] ↔ s=r) ∧
  Slice.Decoded (Select.packet A pad) i r

def Star (Q : (machine A).toTM.Q → Prop) (t : ℕ) :=
  ∃ B, original A pad B ∧ Controls (Select.packet A pad) Q B ∧
    ∀ i∈returnTimes A pad t, ∃ h C r, Single A pad B i h C r

def RealAt (i : ℕ) (r : Bits) :=
  let P := Select.packet A pad
  ∃ z y, P.D.toTM.reachesIn i P.cfg z ∧ P.D.toTM.step z=some y ∧ Slice.At P i z y r

theorem construct (Q : (machine A).toTM.Q → Prop) {cf : Cfg j A.Q}
    (rep : Motion.Repeats (Physical.model A).predict u p)
    (start : u≤(Shore.page A pad).length)
    (run : A.reachesIn t (A.initCfg (Shore.page A pad)) cf) (pos : 0<t)
    (clock : stopAt A pad t≤(Select.packet A pad).d)
    (money : (price A u p*((Shore.page A pad).length+t+1))^2≤(Shore.page A pad).length^3) :
    ∃ B, original A pad B ∧ Controls (Select.packet A pad) Q B ∧
      ∀ i∈returnTimes A pad t, ∃ h C r, Single A pad B i h C r ∧ RealAt A pad i r := by
  let P := Select.packet A pad
  let H := stopAt A pad t
  let n := (Shore.page A pad).length
  let w := P.w
  let b := Plain.half j n t w
  have clk : w=2*n+3 := Shore.time_level A pad
  have l : b≤w := min_le_left _ _
  obtain ⟨_,cap,f,path,live,count,small⟩ := exact_prefix A pad run pos
  obtain ⟨hit,_,room⟩ := trim A pad path clock small (Charge.pos ..)
  obtain ⟨time,head,deep,size⟩ := Plain.time_fits (j:=j) (t:=t) clk cap hit
  have fits := (Select.codec A pad).fit
  obtain ⟨D,wf,c,read⟩ := Plain.compile (P:=P) (F:=Physical.model A)
    rep path (marked A pad) room fits hit head l time (start.trans deep.le)
  let R := min (Charge.span j n t) (2^w-1)
  have e : EndAt A pad H R f D := ⟨path,live,room,wf,read⟩
  let y := Motion.changes (Physical.model A) P.cfg H
  have billed (G : RawCircuit) (v : GoodCode P (budget P b D) G) : original A pad G := by
    have gates : G.length≤rate A u p*(w+2^b+R+y+1) := by
      rw [rate,Nat.add_mul,Nat.mul_assoc]
      apply v.2.trans
      exact Nat.add_le_add (Nat.mul_le_mul_left _ c) (Nat.mul_le_mul_left _
        (show w+2^b+1≤w+2^b+R+y+1 from Nat.add_le_add_right
          ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) 1))
    have bill := Plain.invoice (j:=j) (n:=n) (t:=t) clk size
      (min_le_left (Charge.span j n t) (2^w-1)) count gates
    exact ⟨v.1,(RawCircuit.encode_length_le _ _ G rfl v.1.2).trans (bill.trans money)⟩
  obtain ⟨B,fee,controls,select⟩ := compile P Q H b l fits time D wf
  refine ⟨B,billed B fee,controls,fun i mem => ?_⟩
  obtain ⟨lt,z,pre,faithful,_⟩ := return_mem A pad run mem
  obtain ⟨G,h,top,diff,observed⟩ := select i lt
  obtain ⟨r,len,only,decoded,y,step,row⟩ := target_exact A pad e clock lt pre faithful observed
  exact ⟨h,G,r,⟨billed G top,diff,len,only,decoded⟩,z,y,pre,step,row⟩

theorem build (Q : (machine A).toTM.Q → Prop) {cf : Cfg j A.Q}
    (rep : Motion.Repeats (Physical.model A).predict u p)
    (start : u≤(Shore.page A pad).length)
    (run : A.reachesIn t (A.initCfg (Shore.page A pad)) cf) (pos : 0<t)
    (clock : stopAt A pad t≤(Select.packet A pad).d)
    (money : (price A u p*((Shore.page A pad).length+t+1))^2≤(Shore.page A pad).length^3) :
    Star A pad Q t := by
  obtain ⟨B,b,ctl,all⟩ := construct A pad Q rep start run pos clock money
  refine ⟨B,b,ctl,fun i m => ?_⟩
  obtain ⟨h,C,r,item,_⟩ := all i m
  exact ⟨h,C,r,item⟩

def Radius (K : ℕ) (Q : (machine A).toTM.Q → Prop) :=
  ∃ t, 2≤t ∧ (Shore.page A pad).length^3≤K*(returnTimes A pad t).card ∧ Star A pad Q t

theorem always (run : ∀ p t, ∃ f, A.reachesIn t (A.initCfg p) f) :
    ∃ K N, 0<K ∧ ∀ pad, N≤(Shore.page A pad).length →
      ∀ Q : (machine A).toTM.Q → Prop, Radius A pad K Q := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  have pos : 0<price A u p := by unfold price Plain.coeff;positivity
  obtain ⟨K,N,k,all⟩ := enough A _ u pos
  refine ⟨K,N,k,fun pad l Q => ?_⟩
  obtain ⟨t,big,count,start,clock,pay⟩ := all pad l
  obtain ⟨f,step⟩ := run (Shore.page A pad) t
  exact ⟨t,big,count,build A pad Q rep start step (by omega) clock pay⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.build
#print axioms CoastlineQ.Own.Bare.always
