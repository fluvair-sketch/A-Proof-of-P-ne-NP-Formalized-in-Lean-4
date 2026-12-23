import OwnCubePressPlainMachine

/-! Reproduce the finite reader, a legal anchor and the original
ExactHit law for every batch made of the control questions. The
same reader provably fails the global correctness field of Supply.
No restricted reader is substituted into the actual Supply type. -/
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

namespace Plain
open PNP.Transfer (Reader)
open PNP.Weaving (Batch Active ExactHit response first Addr direction direction_ne binary_bound)
open PNP.MixedDirections (word indices readable edge_iff_decoder)
open _root_.Weave.Anchored (Rows Accepts)
open _root_.Weave.OddCube (Corner)
variable {E n : ℕ} {r : Reader} {a : Rows}

def input (x y : Bits) :=
  ∃ (E : ℕ) (i j : Slot E) (dir lock : Bool),
    x=(print dir lock E).encode ∧ y=w i j

theorem correct_on (law : Reads r) {x y : Bits} (h : input x y) :
    r.answers x y=true ↔ Live x y := by
  obtain ⟨E,i,j,dir,lock,rfl,rfl⟩ := h
  exact (law _ _).trans (full (digits E i) (digits E j) dir lock).2

def agrees (b : Batch n) :=
  ∀ i∈b.order, input b.formula (b.pref i)

theorem hit (law : Reads r) (legal : Accepts a) (b : Batch n) (on : agrees b)
    (live : ∃ i, Active b i) : ExactHit b a (response r a b) := by
  have choose : ∃ i, PNP.Weaving.first r b=some i ∧ Active b i := by
    obtain ⟨i,m,ok⟩ := live
    unfold PNP.Weaving.first
    cases h : b.order.find? (fun j => r.answers b.formula (b.pref j)) with
    | none => exact False.elim (List.find?_eq_none.mp h i m ((correct_on law (on i m)).mpr ok))
    | some j =>
      have m := List.mem_of_find?_eq_some h
      have marked := List.find?_some h
      exact ⟨j,rfl,m,(correct_on law (on j m)).mp marked⟩
  obtain ⟨i,atI,active⟩ := choose
  have val (M : Addr n) : response r a b M=direction a (M (word i)) := by
    simp [response,atI]
  have mem : i∈indices (readable (response r a b)) := by
    refine ⟨direction a,(edge_iff_decoder _ _ _).mpr ?_⟩
    exact ⟨(b.full i).mp active.1,direction_ne legal,id,val⟩
  have sub := Set.ncard_le_one_iff_subsingleton.mp (binary_bound (response r a b))
  exact ⟨i,active,val,Set.ext fun j =>
    ⟨fun m => Set.mem_singleton_iff.mpr (sub m mem),
      fun h => (Set.mem_singleton_iff.mp h).symm ▸ mem⟩⟩

def bit (r : Reader) (dir : Bool) (S : Finset (Slot E)) (i j : Slot E) :=
  r.answers (print dir (decide (i∉S)) E).encode (w i j)

theorem computes (law : Reads r) (dir : Bool) (S : Finset (Slot E)) (i j : Slot E) :
    bit r dir S i j=true ↔ ok S i j := by
  have a := full (digits E i) (digits E j) dir (decide (i∉S))
  rw [bit,w,law,a.2,a.1,(digits E).injective.eq_iff,cell]
  simp [or_comm]

def table (r : Reader) (dir : Bool) (S : Finset (Slot E)) : Square E :=
  Matrix.of fun i j => if bit r dir S i j then 1 else 0

def kernel (r : Reader) (dir : Bool) (S : Finset (Slot E)) (e : Corner ↪ Slot E) :
    FinalWeave.Kernel.Panel := fun i j =>
  decide (∃ k, bit r dir S (e i) (e k)=true ∧ k≠j)

theorem computes_both (law : Reads r) (dir : Bool) (S : Finset (Slot E)) :
    table r dir S=raw S ∧ ∀ e, kernel r dir S e=panel S e := by
  constructor
  · ext i j
    simp only [table,raw,Matrix.of_apply,computes law]
  intro e
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [kernel,panel,decide_eq_true_iff,computes law]

theorem local_source :
    ∃ (r : Reader) (a : Rows), Reads r ∧ Accepts a ∧
      (∃ alphabet : List (List ℕ), ∀ x p,
        PNP.TriangleSimulation.signature r.level (pair x p)∈alphabet) ∧
      (∀ n, ∀ b : Batch n, agrees b → (∃ i, Active b i) → ExactHit b a (response r a b)) ∧
      (∀ x p, r.answers x p=true → Live x p) ∧
      (∀ x p, input x p → (r.answers x p=true ↔ Live x p)) ∧
      (∀ E dir, ∀ S : Finset (Slot E), table r dir S=mask S ∧
        ∀ e, kernel r dir S e=panel S e) ∧
      ¬PNP.Transfer.Correct r := by
  obtain ⟨r,ready,bad,sound,finite⟩ := exists_reader
  obtain ⟨a,_,legal,_⟩ := (_root_.Weave.Anchored.anchored_spectrum
    (show _root_.Weave.OddCube.Odd _root_.Weave.OddCube.delta from rfl)
    (true,false,false) _root_.Weave.SharedFaces.zero).mpr
    (by unfold _root_.Weave.SharedFaces.zero;decide)
  exact ⟨r,a,ready,legal,finite,fun _ => hit ready legal,sound,fun _ _ => correct_on ready,
    fun _ dir S => ⟨(computes_both ready dir S).1.trans (raw_eq S),
    (computes_both ready dir S).2⟩,bad⟩

end Plain

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.correct_on
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.hit
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.computes_both
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.local_source
