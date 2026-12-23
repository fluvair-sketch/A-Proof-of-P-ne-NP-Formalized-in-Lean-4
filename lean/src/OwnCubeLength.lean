import OwnCubeWeave

/-! The resource in this file is the minimum *encoded length of
a well-formed circuit* reproducing one K15 word. It is neither a
running time nor the cost of computing every entry of a predicate.
A rejected table has a seven-bit representative. For the accepted
word the exact price is the shortest full code of the same page. -/
namespace CoastlineQ.Own.Cube.Level
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Saturation hiding W
open Drop (folded output words on_bad ordinary Contract)
open FinalWeave.Kernel (Panel)
open Context
open Quant
open scoped Classical
noncomputable section

variable {ι : Type} {P : Packet} {k l : ℕ} {A : TM k} {c : W} {B : Panel}
    {q : Polynomial ℕ} {D : RawCircuit} {f : Rule ι}

theorem floor {w : ℕ} (wf : D.WellFormed w) : 7≤D.encode.length := by
  cases D with
  | nil => exact (wf.1 rfl).elim
  | cons g t =>
    simp only [RawCircuit.encode,List.length_append,NatCode.length_encode,List.length_cons,
      List.flatMap_cons,RawGate.encode,List.length_nil]
    omega

theorem exists_full (own : Shore.real A l) :
    ∃ c, Crossing.shortest (Shore.page A l) c := by
  let p := Shore.page A l
  obtain ⟨U,mem⟩ := FinalWeave.Cube.pool (Shore.width p)
  obtain ⟨G,_,_,ok⟩ := Coast.Native.finite (Shore.negative own)
    (Select.packet A l).state U (Nat.succ_pos U.card) (Nat.le_succ _)
  have valid : p∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  apply Crossing.least (c:=G.encode)
  exact ⟨valid,fun z w => (Block.worker A l G z).mpr (ok z ((mem z).mpr w))⟩

theorem as_circuit (own : Shore.real A l) (big : 131072≤(Shore.page A l).length)
    (good : Crossing.Full (Shore.page A l) c) :
    ∃ D : RawCircuit, c=D.encode ∧ D.WellFormed (width (Select.packet A l).w) := by
  obtain ⟨T,core⟩ := core_exists good.1 (Shore.no own)
  obtain ⟨G,only⟩ := Head.real_test own big
  obtain ⟨r,⟨whereAt,label⟩,_⟩ := Head.unique (C:=G) only core
  exact Pinned.wellformed A label (good.2 r (core.typed r whereAt))

def Costs (p : W) (q : Polynomial ℕ) (P : Packet) (B : Panel) :=
  {n : ℕ | ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.encode.length=n ∧
    Drop.output (folded q p C.encode)=Drop.output B}

theorem success (own : Shore.real A l) (big : 131072≤(Shore.page A l).length)
    (contract : Contract q) (shortest : Crossing.shortest (Shore.page A l) c)
    (yes : Drop.output B=1) : IsLeast (Costs (Shore.page A l) q (Select.packet A l) B) c.length := by
  obtain ⟨D,e,ok⟩ := as_circuit own big shortest.1
  constructor
  · have unit := (ordinary contract _ _).mpr shortest.1
    rw [e] at unit
    exact ⟨D,ok,congrArg List.length e.symm,unit.trans yes.symm⟩
  rintro _ ⟨C,_,rfl,v⟩
  exact shortest.2 _ ((ordinary contract _ _).mp (v.trans yes))

theorem failure (own : Shore.real A l) (large : 7≤(Shore.page A l).length^3)
    (contract : Contract q) (no : Drop.output B=0xd93) :
    IsLeast (Costs (Shore.page A l) q (Select.packet A l) B) 7 := by
  constructor
  · have fee := (Byte.size false).trans_le large
    exact ⟨Byte.tiny false,(Byte.formed false _).1,Byte.size _,
      (congrArg Drop.output (on_bad contract (Shore.no own) fee)).trans (words.2.trans no.symm)⟩
  rintro _ ⟨C,wf,rfl,_⟩
  exact floor wf

def amount (P : Packet) (L : ℕ) (f : Rule ι) (D : RawCircuit) :=
  if Passes P f D then L else 7

theorem least (own : Shore.real A l) (big : 131072≤(Shore.page A l).length)
    (contract : Contract q) (shortest : Crossing.shortest (Shore.page A l) c)
    (f : Rule ι) (D : RawCircuit) :
    let p := Shore.page A l
    let P := Select.packet A l
    IsLeast (Costs p q P (Context.table P (diagonal P f D))) (amount P c.length f D) := by
  intro p P
  by_cases yes : Passes P f D
  · rw [amount,ite_eq_left yes]
    apply success own big contract shortest
    exact (congrArg Drop.output (congrArg Drop.normal (decide_eq_false (not_not.mpr yes)))).trans words.1
  rw [amount,ite_eq_right yes]
  have charge : 7≤p.length^3 := (by decide : 7≤131072^3).trans (Nat.pow_le_pow_left big _)
  apply failure own charge contract
  exact (congrArg Drop.output (congrArg Drop.normal (decide_eq_true yes))).trans words.2

theorem increasing {t u : ℕ} {r s : W} {C : RawCircuit}
    (own : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (early : Bare.RealAt A l t r) (left : Fault (Shore.page A l) C.encode r)
    (wf : C.WellFormed (width (Select.packet A l).w))
    (late : Bare.RealAt A l u s) (right : Fault (Shore.page A l) D.encode s)
    (wg : D.WellFormed (width (Select.packet A l).w)) (order : t<u)
    (best : Crossing.shortest (Shore.page A l) c) :
    amount (Select.packet A l) c.length f C ≤ amount (Select.packet A l) c.length f D := by
  let P := Select.packet A l
  by_cases good : Passes P f C
  · have after := (Context.next big law early left wf late right wg order
      ((rise law early left wf).mp good)).1
    rw [amount,ite_eq_left good,amount,ite_eq_left after]
  rw [amount,ite_eq_right good,amount]
  split
  · have high : (Shore.page A l).length^3 < c.length := by
      apply lt_of_not_ge
      intro fee
      exact Shore.no own ((Shore.original _).mpr ⟨best.1.1,c,fee,best.1.2⟩)
    exact (floor wf).trans (left.1.trans high.le)
  exact le_rfl

end
end CoastlineQ.Own.Cube.Level
#print axioms CoastlineQ.Own.Cube.Level.exists_full
#print axioms CoastlineQ.Own.Cube.Level.least
#print axioms CoastlineQ.Own.Cube.Level.increasing
