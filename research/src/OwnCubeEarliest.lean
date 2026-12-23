import OwnCubeDecisive
import OwnCubeMain

/-! There is a concrete discrepancy between two kinds of cycles.
Changing a row selected by an algorithm can reverse a sign. By
contrast, blocking a real old premise with a global one-KEEP
defect strictly increases the physical clock. The earliest defect
therefore survives any nonempty conjunction, regardless of price. -/
namespace CoastlineQ.Own.Cube.Chrono
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Pinned (GoodAt)
open Quant
open Decisive
open FinalWeave.Cube
open Port PNP.Replay
open scoped Classical
noncomputable section

variable {ι : Type} {k E t u : ℕ} {A : TM k} {d : ℕ} {x : Qualified A}
    {r s : Bits} {C D : RawCircuit} {b : Board E}

theorem miss (step : Bare.RealAt A d t r) (single : Fault (Shore.page A d) C.encode r) :
    Miss (Select.packet A d) (inv (Select.packet A d) C) r t := by
  obtain ⟨z,y,_,_,dec⟩ := step
  have dom : Shore.page A d∈Shore.dom := NativeSafety.uniformCompactDomain_own A d
  refine ⟨⟨viewMeta z,Slice.heads (viewMeta y),Slice.fields z y,dec⟩,?_,?_⟩
  · exact mt (Block.worker A d C r).mpr ((single.2.2 _ single.2.1).mpr rfl)
  exact fun w h => (Block.worker A d C w).mp ((single.pass dom w).mpr h)

theorem points_forward (a : Bare.RealAt A d t r) (b : Bare.RealAt A d u s)
    (single : Fault (Shore.page A d) C.encode r) (blocks : Block.Stops (Select.packet A d) C s) :
    t<u := by
  obtain ⟨_,_,p,m,h⟩ := b
  exact (miss a single).strict (Select.codec A d) (Select.space A d) p m h blocks

theorem impossible (a : Bare.RealAt A d t r) (b : Bare.RealAt A d u s)
    (left : Fault (Shore.page A d) C.encode r) (right : Fault (Shore.page A d) D.encode s) :
    ¬(Block.Stops (Select.packet A d) C s ∧ Block.Stops (Select.packet A d) D r) :=
  fun both => Nat.lt_asymm (points_forward a b left both.1) (points_forward b a right both.2)

theorem times (origin : Origin A x b) :
    ∃ h : Slot E → ℕ, Function.Injective h ∧ ∀ i, Bare.RealAt A x.val (h i) (b.row i) := by
  obtain ⟨_,h,inj,e⟩ := origin
  refine ⟨h,inj,fun i => ?_⟩
  obtain ⟨z,y,_,p,s,a,_⟩ := (e i).2.2
  refine ⟨z,y,p,s,?_⟩
  change Migrate.decode A x.val (b.row i) = some (.closure (h i) (viewMeta z)
    (Slice.heads (viewMeta y)) (Slice.fields z y))
  rw [Migrate.decode,Shore.time_level]
  exact a

variable {f : (ι → Bool) → Bool} {codes : ι → RawCircuit}
  {row : ι → Bits} {clock : ι → ℕ} {T : Finset Bits}

theorem earliest {S : Finset ι} (active : S.Nonempty) (support : Uses f S)
    (actual : ∀ i, Bare.RealAt A d (clock i) (row i))
    (single : ∀ i, Fault (Shore.page A d) (codes i).encode (row i)) :
    let P := Select.packet A d
    ∃ i∈S, (∀ j∈S, clock i≤clock j) ∧
      ¬GoodAt P (Decisive.combine P f (fun j => inv P (codes j))) (row i) := by
  obtain ⟨i,m,least⟩ := Finset.exists_min_image S clock active
  have evidence := fun j => miss (actual j) (single j)
  obtain ⟨z,y,path,step,dec⟩ := actual i
  let P := Select.packet A d
  have label : decodeTrialBits (k:=2) P.w P.state (row i) =
      some (.closure (clock i) (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)) := dec
  obtain ⟨valid,_,bad⟩ := (evidence i).at_time _ _ _ label
  refine ⟨i,m,least,fun repaired => ?_⟩
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ label,Stop.transition] at repaired
  have prior := Decisive.old (P:=P) support (fun j => inv P (codes j))
    (clock i) (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)
    (fun j h => (evidence j).required (Select.codec A d) (Select.space A d)
      path step dec (least j h))
  have got := repaired valid prior
  exact Bool.false_ne_true (bad.symm.trans ((support _).mp got i m))

theorem no_patch [Fintype ι] (core : Core (Shore.page A d) T)
    (size : 7≤(Shore.page A d).length^3) (law : Decisive.Law f)
    (actual : ∀ i, Bare.RealAt A d (clock i) (row i))
    (single : ∀ i, Fault (Shore.page A d) (codes i).encode (row i)) :
    let P := Select.packet A d
    ¬∀ r∈T, GoodAt P (Decisive.combine P f (fun i => inv P (codes i))) r := by
  rcases Decisive.form law with ⟨b,h⟩|⟨S,active,support⟩
  · exact Decisive.constant A d size core _ b h
  obtain ⟨i,_,_,miss⟩ := earliest active support actual single
  exact fun all => miss (all _ ((compulsory (single i)).2 _ core))

theorem on_board (origin : Origin A x b) (core : Core b.page T)
    (size : 7≤b.page.length^3)
    {f : (Slot E → Bool) → Bool} (law : Decisive.Law f) {C : Slot E → RawCircuit}
    (single : ∀ i, Fault b.page (C i).encode (b.row i)) :
    let P := Select.packet A x.val
    ¬∀ r∈T, GoodAt P (Decisive.combine P f (fun i => inv P (C i))) r := by
  obtain ⟨h,_,time⟩ := times origin
  have eq : b.page=Shore.page A x.val := origin.1
  rw [eq] at core size single
  exact no_patch core size law time single

end
end CoastlineQ.Own.Cube.Chrono
#print axioms CoastlineQ.Own.Cube.Chrono.points_forward
#print axioms CoastlineQ.Own.Cube.Chrono.earliest
#print axioms CoastlineQ.Own.Cube.Chrono.no_patch
