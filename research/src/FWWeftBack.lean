import FWWeftPrepare
import FWWeftBit
import FWWeftRun

/-! Test a native challenge using the identical paid book. Replaying
    a history and preserving the list of previously passed tests are
    different predicates, even with P, T, and the supply fixed. -/
namespace FinalWeave.Weft
open Complexity Complexity.TM KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process stride)
open _root_.CoastlineQ.Own.Cube.Observation (cover visible)
open Feedback.Native (defend)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open QuantDirection (target)
open scoped Classical
noncomputable section
variable {p z : Bits} {n E K : ℕ} {m : Cube.Machines} {s : Supply}
    {P : Pairs p n} {T V : Finset Bits} {S U : Finset (Slot E)}

open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (agrees demand)
variable {t b : ℕ} {F H R : Bits → Bits} {M : TM b} {W : ℕ → ℕ}

def exchange (P : Pairs p n) (T : Finset Bits) (F H : Bits → Bits) (t : ℕ) :=
  ∀ (X : Input n) (i : Fin n), let old := P.row i (!(X i))
    old∈(log F H p t).tests ∧ old≠failure F H p t ∧
    (∀ c∈cover p (P.full X i T).toFinset,
      demand p c (failure F H p t) ∧ ¬agrees p c (log F H p t).tests ∧
      ∀ r∈T, ¬demand p c r ↔ r = old) ∧
    ∀ c, agrees p c (log F H p t).tests → demand p c old ∧ ¬demand p c (failure F H p t)

theorem earlier (P : Pairs p n) (a : Trail.Final F H p (t+1) T)
    (free : failure F H p t∉Cube.forcedSet p) : exchange P T F H t := by
  intro X i old
  have must : old∈Cube.forcedSet p := P.required _ _
  have ne : old≠failure F H p t := fun e => free (e ▸ must)
  have mem : old∈T := (Cube.member.mp must).2 T a.core
  obtain ⟨j,lt,atJ⟩ := a.appears.mp mem
  have early : j<t := by
    have diff : j≠t := by rintro rfl;exact ne atJ.symm
    omega
  have prior : old∈(log F H p t).tests := (a.mem (Nat.le_succ _)).mpr ⟨j,early,atJ⟩
  refine ⟨prior,ne,fun c good => ?_,fun c keep =>
    ⟨keep.2 _ prior,(LastStep.terminal a).2.2.1 c keep⟩⟩
  have bad : ¬demand p c old := P.unused X i a.core good
  have pass (r) (h : r∈T) (away : r≠old) : demand p c r :=
    good.2 r (List.mem_toFinset.mpr (((P.facet X i a.core).exactSet r).mpr ⟨h,away⟩))
  exact ⟨pass _ (a.rows _ (Nat.lt_succ_self _)).2.1.1 ne.symm,fun k => bad (k.2 _ prior),
    fun r h => ⟨fun miss => Classical.byContradiction (fun away => miss (pass r h away)),
      fun eq => eq.symm ▸ bad⟩⟩

def travel (s : Supply) (m : Cube.Machines) (z : Bits) (C : Query.Boundary P M)
    (K : ℕ) (X Y : Input n) (i : Fin n) :=
  plentiful s m P z C.record ∨
    (C.record X=C.record Y ∧ Query.Again C X Y i (n/2) ∧
      ∃ d r, p.length^7<10*K*d ∧ Pairs.Read M p (Query.payload P X i) (C.clock X+d) r ∧
        Pairs.Read M p (Query.payload P Y i) (C.clock Y+d) r)

def back (s : Supply) (m : Cube.Machines) (P : Pairs p n) (z : Bits)
    (f : Slot E → Input n) (R : Bits → Bits) (w : Book E) (D : Finset (Slot E))
    (X Y : Input n) (i : Fin n) (code : Vec E → Input n) :=
  let src := fun A => R (Complexity.pair p (answer m P A i))
  (∀ A : Input n, src A∈SAT.language ∧ w.run=Press.replay s P (src A) f D false) ∧
  ∀ h k : Slot E, h≠k →
    ∃ g : Slot E → Input n, Function.Injective g ∧ g h=X ∧ g k=Y ∧
      (∀ j, ∃ v, g j=code v) ∧
      (∀ L d, Press.replay s P z f L d=Press.replay s P z g L d) ∧
      (∀ A : Input n, w.run=Press.replay s P (src A) g D false)

def tested (a : Panel s m P z E) (C : Query.Boundary P M)
    (K : ℕ) (V T : Finset Bits) (f : Slot E → Input n) (R : Bits → Bits)
    (w : Book E) (D : Finset (Slot E)) (x y : Vec E) (l : Slot E) :=
  let X := a.code x
  let Y := a.code y
  let i := a.site l
  Contrast s m P z V T X Y i ∧ travel s m z C K X Y i ∧ back s m P z f R w D X Y i a.code

set_option maxHeartbeats 1000000 in
theorem test (a : Panel s m P z E) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (core : Cube.Core p T) (agree : Agreement m p T V K P) (pos : 0<K)
    (src : Press.SourceTest R) (sat : z∈SAT.language)
    (f : Slot E → Input n) (inj : Function.Injective f)
    (run : M.ComputesInTime (Query.pick m.F) W) (C : Query.Boundary P M)
    (fixed : plentiful s m P z C.record ∨ ∀ x y, C.record (a.code x)=C.record (a.code y))
    (w : Book E) (D : Finset (Slot E)) (same : w.run=Press.replay s P z f D false)
    {x y : Vec E} {l : Slot E} (ne : x l≠y l) : tested a C K V T f R w D x y l := by
  have diff : x≠y := fun eq => ne (congrFun eq l)
  refine ⟨a.contrast valid no core agree sat ne,?_,?_⟩
  · rcases fixed with many|one
    · exact .inl many
    exact .inr ((a.motion valid no agree.scale pos ne agree.algorithm.2 run C).resolve_left
      (not_not.mpr (one x y)))
  unfold back
  let source := fun A => R (Complexity.pair p (answer m P A (a.site l)))
  have pass (A : Input n) : source A∈SAT.language :=
    Press.from_fault src valid (check valid no core agree A (a.site l)).fault
  refine ⟨fun A => ⟨pass A,same.trans
    (LastStep.same_run s P f inj sat (pass A) D false false)⟩,fun h k apart => ?_⟩
  obtain ⟨g,one,left,right,inside,eq⟩ := WeftRun.place s P f inj sat a.code a.inj x y diff h k apart
  exact ⟨g,one,left,right,inside,fun L d => eq z sat L d d,
    fun A => same.trans (eq _ (pass A) D false false)⟩

end
end FinalWeave.Weft
#print axioms FinalWeave.Weft.earlier
#print axioms FinalWeave.Weft.test
