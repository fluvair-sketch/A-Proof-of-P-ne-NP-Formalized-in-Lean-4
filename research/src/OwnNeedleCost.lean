import OwnNeedleTarget

/-! One prefix through the whole selected portion of the run,
one fixed tail, and all the variable blocks are charged together.
The measured output is the original unary gate code. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant Slice
open scoped Classical
noncomputable section

variable {j t u p : ℕ} (A : TM j) (x : Qualified A)

def rate (A : TM j) (u p : ℕ) := 2*Plain.scaleCost (machine A) u p+40
def price (A : TM j) (u p : ℕ) := Plain.coeff (rate A u p) j

theorem high (u p : ℕ) : 0<price A u p ∧ Plain.price A u p≤price A u p := by
  unfold price rate Plain.price Plain.coeff
  refine ⟨by positivity, Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)⟩
  omega

def Single (i : ℕ) (base : Bits) (pos : ℕ) (C : RawCircuit) (r : Bits) :=
  Flip C.encode base pos ∧ Slice.Only A x r C ∧ Slice.Critical A x i r

theorem build {cf : Cfg j A.Q} (rep : Motion.Repeats (Physical.model A).predict u p)
    (start : u≤length A x)
    (run : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (pos : 0<t)
    (money : (price A u p*(length A x+t+1))^2≤(length A x)^3) :
    ∃ base : Bits, ∀ i∈returnTimes A x t,
      ∃ a C r, Single A x i base a C r := by
  let H := stopAt A x t
  let n := length A x
  let w := (packet A x).w
  let b := Plain.half j n t w
  have l : b≤w := min_le_left _ _
  obtain ⟨_,cap,f,path,live,count,small⟩ := exact_prefix A x run pos
  obtain ⟨hit,_,room⟩ := Physical.precise A x path small (Charge.pos ..)
  obtain ⟨time,head,deep,size⟩ := Plain.time_fits (j:=j) (t:=t) (Size.clock A x) cap hit
  obtain ⟨D,wf,c,read⟩ := Plain.compile (P:=packet A x) (F:=Physical.model A)
    rep path (Physical.marked A x) room (Own.legal A x).1.fit hit head l time (start.trans deep.le)
  let R := min (Charge.span j n t) (2^w-1)
  have e : EndAt A x H R f D := ⟨path,live,room,wf,read⟩
  obtain ⟨base,compileAt⟩ := compile (packet A x) H b l time D wf
  refine ⟨base,fun i mem => ?_⟩
  obtain ⟨lt,z,pre,faithful,_⟩ := return_mem A x run mem
  obtain ⟨G,k,top,lengthBound,diff,observed⟩ := compileAt (i+1) lt
  let y := Motion.changes (Physical.model A) (packet A x).cfg H
  have gates : G.length≤rate A u p*(w+2^b+R+y+1) := by
    rw [rate,Nat.add_mul,Nat.mul_assoc]
    apply lengthBound.trans
    exact Nat.add_le_add (Nat.mul_le_mul_left _ c) (Nat.mul_le_mul_left _
      (show w+2^b+1≤w+2^b+R+y+1 from Nat.add_le_add_right
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) 1))
  have bill := Plain.invoice (j:=j) (n:=n) (t:=t) (Size.clock A x) size
    (min_le_left (Charge.span j n t) (2^w-1)) count gates
  have low : original A x G := ⟨top,(RawCircuit.encode_length_le _ _ G rfl top.2).trans
    (bill.trans money)⟩
  obtain ⟨r,one,crit⟩ := target e hit lt pre faithful observed low
  exact ⟨k,G,r,diff,one,crit⟩

theorem many_codes (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
    ∃ (t : ℕ) (base : Bits), 2≤t ∧ (length A x)^3≤K*(returnTimes A x t).card ∧
      ∀ i∈returnTimes A x t, ∃ a C r, Single A x i base a C r := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  let k := price A u p
  obtain ⟨pos,more⟩ := high A u p
  refine ⟨(16*k)^2*2,max u ((8*k)^2),by unfold k;positivity,fun x g => ?_⟩
  obtain ⟨start,large⟩ := max_le_iff.mp g
  obtain ⟨a,b,h⟩ := funds pos large
  let n := length A x
  let t := fuel k n
  have low : (Plain.price A u p*(n+t+1))^2≤n^3 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ more) _).trans b
  obtain ⟨f,run⟩ := initial_run A x active rep start low
  obtain ⟨base,all⟩ := build A x rep start run a b
  have two : 2≤t := by
    have ample : 8*k≤Nat.sqrt n := Nat.le_sqrt.mpr (by simpa only [pow_two] using large)
    have m : 0<n := lt_of_lt_of_le (by unfold k;positivity) large
    apply (Nat.le_div_iff_mul_le (show 0<4*k by unfold k;positivity)).mpr
    have cnt := Nat.mul_le_mul_left n ample
    have gt := Nat.le_mul_of_pos_left (8*k) m
    unfold Size.width
    omega
  refine ⟨t,base,two,?_,all⟩
  rw [Nat.mul_assoc,Nat.mul_comm 2]
  exact h.trans (Nat.mul_le_mul_left _ (Slice.many A x two))

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.build
#print axioms CoastlineQ.Own.Needle.many_codes
