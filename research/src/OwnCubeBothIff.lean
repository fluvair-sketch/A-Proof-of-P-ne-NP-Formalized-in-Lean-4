import OwnCubeFreedom

/-! The early tests alone form a feasible family. Nevertheless
requiring their repair by a single row-preserving operation AND
a realizable K15 word at the reserved later input has exactly the
truth value of Q. The forward proof never invokes a negative page,
a minimal core, or the purported separation. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant
open Pinned (GoodAt)
open Saturation.Drop (Contract folded output ordinary words on_good)
open scoped Classical
noncomputable section

variable {ι : Type} {k : ℕ} {A : TM k} {l t : ℕ} {r : Bits} {D : RawCircuit}
    {T : Finset Bits} {q : Polynomial ℕ}
    {C : ι → RawCircuit} {clock : ι → ℕ} {line : ι → Bits}

structure Ordered (A : TM k) (l : ℕ) (C : ι → RawCircuit) (clock : ι → ℕ)
    (line : ι → Bits) (D : RawCircuit) (r : Bits) (t : ℕ) : Prop where
  size : 4096≤(Shore.page A l).length
  paid : Paid (Select.packet A l) (Shore.page A l).length C
  events : ∀ i, Bare.RealAt A l (clock i) (line i)
  one : ∀ i, Fault (Shore.page A l) (C i).encode (line i)
  later : Bare.RealAt A l t r
  last : Fault (Shore.page A l) D.encode r
  formed : D.WellFormed (width (Select.packet A l).w)
  order : ∀ i, clock i<t

def EarlyFace (p : Bits) (P : Packet) (q : Polynomial ℕ) (line : ι → Bits)
    (C : ι → RawCircuit) (D : RawCircuit) :=
  ∃ f : Rule ι, Reliable P p.length f ∧
    (∀ i, GoodAt P (mix P f C) (line i)) ∧ SameWord p q P f D

theorem Ordered.feasible (h : Ordered A l C clock line D r t) :
    D.encode.length≤(Shore.page A l).length^3 ∧
      ∀ i, demand (Shore.page A l) D.encode (line i) := by
  have v : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  refine ⟨h.last.1,fun i => (h.last.pass v _).mpr ?_⟩
  intro e
  obtain ⟨_,_,_,_,early⟩ := h.events i
  obtain ⟨_,_,_,_,late⟩ := h.later
  rw [e] at early
  exact (h.order i).ne (Trial.closure.inj (Option.some.inj (early.symm.trans late))).1

theorem Ordered.full (h : Ordered A l C clock line D r t)
    {f : Rule ι} (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (early : ∀ i, GoodAt (Select.packet A l) (mix (Select.packet A l) f C) (line i)) :
    ∀ z, GoodAt (Select.packet A l) (mix (Select.packet A l) f C) z := by
  intro z
  by_cases old : ∃ i, z=line i
  · obtain ⟨i,rfl⟩ := old;exact early i
  exact law _ h.paid z (fun i => (Chrono.miss (h.events i) (h.one i)).others _
    (fun e => old ⟨i,e⟩))

theorem Ordered.diag (h : Ordered A l C clock line D r t)
    {f : Rule ι} (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (early : ∀ i, GoodAt (Select.packet A l) (mix (Select.packet A l) f C) (line i)) :
    Passes (Select.packet A l) f D :=
  replace h.size law h.events h.one (h.full law early) h.later h.last h.formed h.order

theorem retrieve (contract : Contract q) {f : Rule ι}
    (fixed : Passes (Select.packet A l) f D)
    (echo : SameWord (Shore.page A l) q (Select.packet A l) f D) :
    ∃ c : Bits, c.length≤(Shore.page A l).length^3 ∧
      Crossing.Full (Shore.page A l) c ∧ output (folded q (Shore.page A l) c)=1 := by
  obtain ⟨c,fee,eq⟩ := echo
  have one : output (folded q (Shore.page A l) c)=1 :=
    eq.trans ((congrArg output (congrArg Saturation.Drop.normal
      (decide_eq_false (not_not.mpr fixed)))).trans words.1)
  exact ⟨c,fee,(ordinary contract _ _).mp one,one⟩

theorem Ordered.original (h : Ordered A l C clock line D r t) (contract : Contract q)
    (joint : EarlyFace (Shore.page A l) (Select.packet A l) q line C D) :
    Shore.page A l∈Shore.Q := by
  obtain ⟨f,law,early,copy⟩ := joint
  obtain ⟨c,fee,full,_⟩ := retrieve contract (h.diag law early) copy
  exact (Shore.original _).mpr ⟨full.1,c,fee,full.2⟩

theorem from_yes (contract : Contract q) (yes : Shore.page A l∈Shore.Q)
    (line : ι → Bits) (C : ι → RawCircuit) (D : RawCircuit) :
    EarlyFace (Shore.page A l) (Select.packet A l) q line C D := by
  obtain ⟨G,price⟩ := Twins.payable A l yes
  let f : Rule ι := fun w _ => Binary.observe G w
  have valid : Crossing.Full (Shore.page A l) G.encode :=
    ⟨price.eligible.1,price.eligible.2.2⟩
  have all (U : ι → RawCircuit) (z : Bits) :
      GoodAt (Select.packet A l) (mix (Select.packet A l) f U) z :=
    (Block.worker A l G z).mp ((Migrate.demand_iff A l G z).mpr (price.all z))
  refine ⟨f,fun U _ z _ => all U z,fun i => all C _,G.encode,price.budget.2,?_⟩
  exact congrArg output (original A l contract G)

theorem Ordered.iff (h : Ordered A l C clock line D r t) (contract : Contract q) :
    EarlyFace (Shore.page A l) (Select.packet A l) q line C D ↔ Shore.page A l∈Shore.Q :=
  ⟨h.original contract,fun yes => from_yes contract yes _ _ _⟩

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.Ordered.feasible
#print axioms CoastlineQ.Own.Cube.Context.Ordered.original
#print axioms CoastlineQ.Own.Cube.Context.Ordered.iff
