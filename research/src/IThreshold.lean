import ITop
import ReadEnd

/-! The exposed inventory threshold for the one-copy pair. Clock
degree one and three letters suffice, independent of the size and
semantics of the public instance and the duration of either game. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT PNP.TriangleSimulation
open LivePairs LiveFork EqualReturn FixedTests ForkCover
open Ports (Bits tile)
open scoped Classical
noncomputable section
attribute [local irreducible] print
variable {x : Bits}

def front (x : Bits) (i : Bool) := delimit (print x) ++ [false,false,false,false,i,false]
theorem end_bits (x : Bits) (i : Bool) : packed (ask x i)=front x i++[!i,false] := by
  simp [packed,ask,Complexity.pair,front,tile]

theorem ternary (x : Bits) (i : Bool) :
    ReadEnd.probe.answer (packed (ask x i))=if i then 1 else 0 := by
  rw [end_bits,ReadEnd.probe_answer]
  cases i <;> rfl

theorem split (x y : Bits) :
    view 3 (ask x false)≠view 3 (ask y true) := by
  change signature 3 (packed (ask x false)) ≠ signature 3 (packed (ask y true))
  rw [end_bits,end_bits]
  exact ReadEnd.signature_ends_ne _ _

theorem threshold (h : ThreeSAT.Witness x []) (k : ℕ) :
    (view k (ask x false)=view k (ask x true) ↔ k≤2) ∧
    (exposed k (ask x false)=exposed k (ask x true) ↔ k≤2) := by
  obtain ⟨_,src⟩ := source h
  have e := (physical src.code src.typed false true).2
  have high : view k (ask x false)=view k (ask x true) → k≤2 := by
    intro eq;by_contra! hi
    exact split x x (LivePairs.lower hi eq)
  refine ⟨⟨high,fun lo => LivePairs.lower lo (congrArg Prod.fst e)⟩,
    ⟨fun eq => high (congrArg Prod.fst eq),fun lo => ?_⟩⟩
  exact Prod.ext (LivePairs.lower lo (congrArg Prod.fst e))
    (funext fun i => LivePairs.lower lo (congrFun (congrArg Prod.snd e) i))

theorem feasible (h : ThreeSAT.Witness x []) :
    yes (ask x true) ↔ Switch.collision (pair x) := by
  rw [involved h]
  constructor
  · intro live
    obtain ⟨b,ok⟩ := some_child (q:=ask x true) ⟨live,nonterminal h _⟩
    exact ((answer h _ b).mp ok).2.resolve_left (by decide)
  intro g
  exact positive ((forced h true true).mpr ⟨rfl,.inr g⟩)

theorem live_test (h : ThreeSAT.Witness x []) :
    packed (ask x true)∈PNP.PrefixLanguage.language ↔ Switch.collision (pair x) :=
  (mem_pairLang_pair PNP.PrefixLanguage.Live _ _).trans (feasible h)

theorem stamp : ∃ pick : List ℕ → ℕ, ∀ x i,
    pick (view 3 (ask x i))=if i then 1 else 0 := by
  have m : ReadEnd.probe∈inventory 3 := mem_inventory.mpr (by decide)
  obtain ⟨f,h⟩ := signature_component m
  exact ⟨f,fun x i => (h (packed (ask x i))).trans (ternary x i)⟩
end
end KnotRoundTrip.Next.Floor
