import OwnCubeOriginPackets

/-! Put the two presentations and the K15 control on one core.
The list chooser is the original D. The header-free two-choice
test is implemented by the original per-row program m.F plus
a check of the proposed code on the supplied prefix. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Pairs (Input)
open Bundle (stride)
open Feedback.Native (defend)
variable {p : Bits} {T V : Finset Bits} {K n : ℕ} {P : Pairs p n}

structure Agreement (m : Machines) (p : Bits) (T V : Finset Bits) (K : ℕ)
    (P : Pairs p n) : Prop where
  scale : Rates p K n
  fixed : Preserves P V
  ordinary : ∃ C : Pairs.Cut P T m.D.M, Pressure P T V K m.D.fn m.D.M C
  algorithm : Query.pick m.F∈FP ∧ Query.Gives (Query.pick m.F)
  bill : ∀ x i, let l := (Query.ask P x i).length
                p.length^7≤5*K*l ∧ l≤153*p.length^7
  recovered : ∀ x i,
    defend m.R.fn p (Query.result P x i (Query.pick m.F))=P.row i (!(x i)) ∧
    ∀ S, Core p S → Query.result P x i (Query.pick m.F)∈cover p (P.full x i S).toFinset
  collision : ∃ x y i, P.now m.D.fn x=P.now m.D.fn y ∧ x i≠y i ∧
    Query.result P x i (Query.pick m.F)≠Query.result P y i (Query.pick m.F) ∧
    ∀ S, Core p S →
      Query.result P x i (Query.pick m.F)∈cover p (P.full x i S).toFinset ∧
      Query.result P y i (Query.pick m.F)∈cover p (P.full y i S).toFinset ∧
      Disjoint (cover p (P.full x i S).toFinset) (cover p (P.full y i S).toFinset)
  blocked : ∀ view : Input n → Bits, (∀ x, (view x).length≤p.length^3) →
    ¬∃ f : Bits → Fin n → Bits, ∀ x i, f (view x) i=Query.result P x i (Query.pick m.F)
  words : ∀ b, ∀ view : Input n → Fin b → Bits,
    (∀ x i, (view x i).length≤p.length^3) → P.Can T view → p.length^3≤20*K*b
  motion : ∀ {k : ℕ} {M : TM k} {H : Bits → Bits} {U : ℕ → ℕ},
    Query.Gives H → M.ComputesInTime H U → ∃ C : Query.Boundary P M,
      Query.Physical C m.D.fn H T K ∧
      ∀ x, 2*p.length+3+Query.cutAt p n≤C.clock x

theorem meet (m : Machines) (valid : p∈Shore.dom) (big : 0<p.length)
    (pos : 0<K) (rates : Rates p K n) (core : Core p T)
    (fixed : V⊆forcedSet p) (eight : V.card≤8) :
    ∃ P : Pairs p n, Agreement m p T V K P := by
  obtain ⟨A,keep⟩ := reserve_eight rates fixed eight
  have alg := Query.same_machine m
  have no := Drop.negative core
  refine ⟨A,⟨rates,keep,pressure pos rates core fixed keep m.chooses m.D.run,alg,
    question_size valid big rates,fun x i => ⟨Query.report A x i valid no alg.2 m.check,
      fun _ a => Query.every_core A x i valid alg.2 a⟩,
    Query.now_fails A valid core alg.2 m.chooses (rates.fee.trans_le (Nat.div_le_self ..)),
    fun _ fee => no_short_query valid core rates alg.2 fee,
    fun _ view fee ready => cubic_words core rates big view fee ready,?_⟩⟩
  intro k M H U yes run
  obtain ⟨C⟩ := Query.enter A valid no yes run rates.many
  let i₀ : Fin n := ⟨0,by have := rates.many;omega⟩
  exact ⟨C,C.physical pos rates valid core m.chooses yes run,fun x => (C.cost x i₀ run).1⟩

def Frozen (p : Bits) (T : Finset Bits) (m : Machines) :=
  ∃ (t : ℕ) (g : Family t → Bits) (v : Variants p g T),
    2≤t ∧ Classes p g ∧ floor p t≤T.card ∧
    Function.Injective (fun i => defend m.R.fn p (g i)) ∧
    (∀ q, Drop.Contract q →
      (¬CanReport p g (fun i => screen q p (g i))) ∧
      ∀ i, Drop.folded q p (g i)=Drop.normal true ∧
        Drop.output (Drop.folded q p (g i))=0xd93) ∧
    (∀ x i j, Drop.output (Drop.restrictTo p (g i) (face v x j))=1 ↔ i=j) ∧
    (∀ i, ∃ x y, face v x i≠face v y i ∧
       cover p (face v x i)=cover p (face v y i) ∧
       Feedback.Native.print m.D.fn p (face v x i).toList=
       Feedback.Native.print m.D.fn p (face v y i).toList)

theorem frozen {t J : ℕ} (m : Machines) (valid : p∈Shore.dom) (core : Core p T)
    (high : 2≤t) (wide : J≤p.length) (cap : p.length^3≤J*t^2)
    {g : Family t → Bits} (family : Classes p g) : Frozen p T m := by
  obtain ⟨v⟩ := family.variants valid core
  have no := Drop.negative core
  have large := sufficient valid high wide cap
  have size := family.size_bound valid no core
  rw [count] at size
  let j : Index t := (⟨0,by omega⟩,⟨0,by omega⟩)
  have ne : (none : Family t)≠some j := by simp
  obtain ⟨q,contract⟩ := Shore.contract
  refine ⟨t,g,v,high,family,size,(family.loss (Y:=Bool) valid no contract m.check ne).2.1,
    fun _ test => ⟨(family.loss (Y:=Bool) valid no test m.check ne).1,
      fun i => ⟨Drop.on_bad test no (family.fee i),(family.kernel valid no test i).2.1⟩⟩,
    rows_iff family v,fun i => ?_⟩
  obtain ⟨x,y,_,_,diff,_,same,out⟩ := twin v family large i m.chooses
  exact ⟨x,y,diff,same,out⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.meet
#print axioms CoastlineQ.Own.Cube.OriginCut.frozen
