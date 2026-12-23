import OwnCubeOriginVariants

/-! The class index is exactly the information needed to answer
all the one-omission requests, even if the naming changes at every
call. This distinction is forced on the outputs of every chooser. -/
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

variable {p c : Bits} {T : Finset Bits} {I Y : Type} {g : I → Bits}
    (v : Variants p g T) (h : Classes p g)

def face (x : Choices p I) (i : I) := (v.board x).erase (v.names x i)

theorem slot_at (x : Choices p I) (i : I) : v.names x i∈v.board x ∧ v.names x i∈misses p (g i) := by
  rw [←Finset.mem_inter,(v.selected x).2]
  exact Finset.mem_singleton_self _

include h

theorem common (x : Choices p I) (i : I) : g i∈cover p (face v x i) := by
  refine ⟨h.fee i,fun r m => ?_⟩
  obtain ⟨ne,inK⟩ := Finset.mem_erase.mp m
  by_contra no
  have bad := missed.mpr ⟨(v.core x).typed _ inK,no⟩
  have conflict : r∈v.board x∩misses p (g i) := Finset.mem_inter.mpr ⟨inK,bad⟩
  rw [(v.selected x).2,Finset.mem_singleton] at conflict
  exact ne conflict

theorem identify {x : Choices p I} {i : I} (pass : c∈cover p (face v x i))
    (y : Choices p I) (j : I) : ¬demand p c (v.names y j) ↔ j=i := by
  have aliases := h.equal j _ (slot_at v x j).2 _ (slot_at v y j).2
  rw [←aliases c pass.1]
  constructor
  · intro bad
    exact Classical.byContradiction fun ne => bad (pass.2 _
      (Finset.mem_erase.mpr ⟨fun eq => ne ((v.selected x).1 eq),(slot_at v x j).1⟩))
  rintro rfl
  exact (missed.mp (Observation.outside (v.core x) pass)).2

theorem distinguish {x y : Choices p I} {i j : I} (pass : c∈cover p (face v x i))
    (also : c∈cover p (face v y j)) : i=j :=
  (identify v h also x i).mp ((identify v h pass x i).mpr rfl)

def Responds (view : Choices p I → I → Y) :=
  ∃ decode : Y → Bits, ∀ x i, decode (view x i) ∈ cover p (face v x i)

theorem factor (view : Choices p I → I → Y) :
    Responds v view ↔ ∀ x i y j, view x i=view y j → i=j := by
  constructor
  · rintro ⟨decode,ok⟩ x i y j same
    have a := ok x i
    rw [same] at a
    exact distinguish v h a (ok y j)
  intro determines
  have possible (u : Y) : ∃ c, ∀ x i, view x i=u → c∈cover p (face v x i) := by
    by_cases seen : ∃ x i, view x i=u
    · obtain ⟨x,i,rfl⟩ := seen
      refine ⟨g i,fun y j same => ?_⟩
      rw [determines y j x i same]
      exact common v h y i
    exact ⟨[],fun y j same => (seen ⟨y,j,same⟩).elim⟩
  choose code success using possible
  exact ⟨code,fun x i => success _ x i rfl⟩

theorem bits [Fintype I] (k : ℕ) :
    (∃ view : Choices p I → I → Fin k → Bool, Responds v view) ↔
      Fintype.card I≤2^k := by
  have scale : Fintype.card (Fin k → Bool)=2^k := by simp
  rw [←scale]
  constructor
  · rintro ⟨view,ok⟩
    let x : Choices p I := fun _ _ => false
    exact Fintype.card_le_of_injective (view x)
      (fun _ _ same => (factor v h view).mp ok x _ x _ same)
  intro size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  exact ⟨fun _ i => e i,(factor v h _).mpr fun _ _ _ _ same => e.injective same⟩

theorem actual {D : Bits → Bits} (choice : Feedback.Native.chooses D)
    (x : Choices p I) (i : I) :
    let c := Feedback.Native.print D p (face v x i).toList
    c∈cover p (face v x i) ∧ ∀ y j, ¬demand p c (v.names y j) ↔ j=i := by
  have paid := covers.mpr (choice p (face v x i).toList
    (fun _ m => (v.core x).typed _ (Finset.mem_erase.mp (Finset.mem_toList.mp m)).2)
    ⟨g i,covers.mp (common v h x i)⟩)
  exact ⟨paid,identify v h paid⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.common
#print axioms CoastlineQ.Own.Cube.OriginCut.identify
#print axioms CoastlineQ.Own.Cube.OriginCut.factor
#print axioms CoastlineQ.Own.Cube.OriginCut.bits
#print axioms CoastlineQ.Own.Cube.OriginCut.actual
