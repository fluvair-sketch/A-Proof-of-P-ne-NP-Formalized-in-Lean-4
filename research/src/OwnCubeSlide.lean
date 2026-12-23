import OwnCubeThreshold
import OwnSweepMath

/-! The time frontier can be placed anywhere. With the original
collapse assumption the reference and the variable cutoff are
handled by one FP predicate. Its input contains the actual query
word and one supplied donor bit. It does not print a cubic guard. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Saturation.Drop (Contract)
open Quant
open scoped Classical
noncomputable section

variable {ι : Type} {k l t : ℕ} {A : TM k} {P : Packet}
    {R F : Bits → Bool} {D : RawCircuit} {q : Polynomial ℕ} {r : Bits}

theorem slide (own : Shore.real A l) (contract : Contract q) (ref : Reference (Select.packet A l) R)
    (h : ℕ) (index : ι) (step : Bare.RealAt A l t r)
    (one : Fault (Shore.page A l) D.encode r)
    (wf : D.WellFormed (width (Select.packet A l).w)) :
    let p := Shore.page A l
    let P := Select.packet A l
    let f := switch P R h index
    Reliable P p.length f ∧ (Passes P f D ↔ h≤t+1) ∧
    (SameRows p P f D ↔ t+1<h) ∧ (SameWord p q P f D ↔ t+1<h) := by
  obtain ⟨_,_,cap⟩ := Select.space A l
  have law := switch_ok (n:=(Shore.page A l).length) ((Nat.le_add_left ..).trans_lt cap) ref h index
  have bit := switch_bit ref step one h index
  obtain ⟨equal,test,_⟩ := exact_bit own contract law step one wf
  have word := test.trans ((not_congr bit).trans not_le)
  exact ⟨law,(rise law step one wf).trans bit,equal.trans word,word⟩

def screen (G : Bits → Bits) (z : Bits) :=
  let p := pairFst (pairFst z)
  let w := pairSnd (pairFst z)
  let h := pairFst (pairSnd z)
  let b := (pairSnd (pairSnd z))[0]?.getD false
  observes G p w=true ∧ (Nat.fromBits h≤Nat.fromBits (w.take (2*p.length+3)) ∨ b=true)

def input (p w : Bits) (h : ℕ) (b : Bool) :=
  pair (pair p w) (pair (Nat.toBits h.size h) [b])

theorem screen_fp {G : Bits → Bits} (cheap : G∈FP) : FPPred (screen G) := by
  have start := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have q := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have w := ((UnaryFn.const 2).mul (UnaryFn.length start)).add (UnaryFn.const 3)
  have cutoff := Sweep.le_fp (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP) (take_mem_FP q w)
  have b := FPPred.getBit (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) (UnaryFn.const 0)
  exact ((reads cheap).comp pairFst_mem_FP).and (cutoff.or b)

theorem computed (A : TM k) (l : ℕ) (G : Bits → Bits) (h : ℕ) (w : Bits)
    (index : ι) (v : ι → Bool) :
    let p := Shore.page A l
    screen G (input p w h (v index)) ↔
      switch (Select.packet A l) (observes G p) h index w v=true := by
  intro p
  have clk : (Select.packet A l).w=2*p.length+3 := Shore.time_level A l
  simp only [screen,input,pairFst_pair,pairSnd_pair,Nat.fromBits_toBits (Nat.lt_size_self h),
    switch,stamp,clk,Bool.and_eq_true,List.getElem?_cons_zero,Option.getD_some]
  split
  · next h => simp [h]
  next h => simp [h]

theorem priced_reference {G : Bits → Bits}
    (full : Crossing.Full (Shore.page A l) (G (Shore.page A l))) :
    Reference (Select.packet A l) (observes G (Shore.page A l)) := by
  obtain ⟨C,e,h⟩ := representation full
  let P := Select.packet A l
  have eq : applyAt P.D P.w (observes G (Shore.page A l))=inv P C := by
    funext t m a v;exact actual e _
  intro r
  rw [eq];exact h r

def Moves (A : TM k) (l : ℕ) (G : Bits → Bits) :=
  let p := Shore.page A l
  let P := Select.packet A l
  Reference P (observes G p) ∧
  ∀ q : Polynomial ℕ, Contract q → ∀ h : ℕ, ∀ (ι : Type) (index : ι),
    let f := switch P (observes G p) h index
    (∀ w v, screen G (input p w h (v index)) ↔ f w v=true) ∧
    ∀ t r, Bare.RealAt A l t r → ∀ C : RawCircuit, Fault p C.encode r →
      C.WellFormed (width P.w) → Reliable P p.length f ∧ (Passes P f C ↔ h≤t+1) ∧
      (SameRows p P f C ↔ t+1<h) ∧ (SameWord p q P f C ↔ t+1<h)

theorem fixed_machine (collapse : Complexity.P=Complexity.NP) (speed : fast A) :
    ∃ G∈FP, FPPred (screen G) ∧ ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
      Contrast A G x.val ∧ Crossing.ticket A G K (Shore.page A x.val) ∧ Moves A x.val G := by
  obtain ⟨G,cheap,_,K,N,pos,ok⟩ := uniform collapse speed
  refine ⟨G,cheap,screen_fp cheap,K,N,pos,fun x large => ?_⟩
  obtain ⟨w,price⟩ := ok x large
  have ref := priced_reference w.1.1
  exact ⟨w,price,ref,fun q h cut _ index => ⟨fun _ _ => computed A x.val G cut _ index _,
    fun _ _ step _ one wf => slide x.property h ref _ _ step one wf⟩⟩

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.slide
#print axioms CoastlineQ.Own.Cube.Context.computed
#print axioms CoastlineQ.Own.Cube.Context.fixed_machine
