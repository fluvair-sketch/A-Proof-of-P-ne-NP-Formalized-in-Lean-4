import OwnCubePlateEscape

/-! Keep the genuine history at every earlier round. One fixed
list of codes works through the entire proper prefix of that
history, including the visible eight-check grid. When the final
row is restored, no list works. The additional failures of the
last code outside the selected core have not been suppressed. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity
open KnotRoundTrip.Next Feedback.Native
open Port PNP.Replay Bundle Context
open FinalWeave.Cube
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l n : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} {p c z : W} {T : Finset W}
    (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early)
local notation "o" => Weave.OddCube.origin

def OnList (U : Finset W) (L : Corner → W) :=
  let P := Select.packet A l
  let p := Shore.page A l
  GridFits s e f L ∧ ∀ i, (L i).length≤p.length^3 ∧
    ∀ r∈U, (demand p (L i) r ↔ Pinned.GoodAt P (diagonal P f (s.code (e i))) r)

theorem active (big : 4096≤(Shore.page A l).length) (last : e o=s.last)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (lost : SecondExchange.total K15Code.f (result s e f)≠1) :
    Passes (Select.packet A l) f (s.code (e o)) := by
  rw [last]
  by_contra absent
  have same := (kept_iff s e big last law).mpr absent
  exact lost (same.symm ▸ Fold.initial b e)

theorem whole_impossible (core : Core (Shore.page A l) T)
    (yes : Passes (Select.packet A l) f (s.code (e o))) :
    ¬∃ L, OnList s e f T L := by
  rintro ⟨L,_,pass⟩
  exact core.whole ⟨_,(pass o).1,fun r m =>
    ((pass o).2 _ (Finset.mem_toList.mp m)).mpr (yes r)⟩

theorem remaining (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (core : Core (Shore.page A l) T) (alone : Alone (Shore.page A l) T c z)
    (avoid : ∀ i, b.row (e i)≠z) :
    OnList s e f (T.erase z) (route s e f c) := by
  have test (i : Corner) : (route s e f c i).length≤(Shore.page A l).length^3 ∧
      ∀ r∈T.erase z, demand (Shore.page A l) (route s e f c i) r ↔
        Pinned.GoodAt (Select.packet A l) (diagonal (Select.packet A l) f (s.code (e i))) r := by
    rw [route]
    split
    · next all => exact ⟨alone.2.1,fun r m =>
        iff_of_true (alone.face.2 r (Finset.mem_toList.mpr m)) (all r)⟩
    next no => exact ⟨(s.correct _).1,fun r _ =>
      (unaltered law (s.correct _) (s.wf _)).mpr no r⟩
  have sub (i) : b.row (e i)∈T.erase z := by
    refine Finset.mem_erase.mpr ⟨avoid i,?_⟩
    exact (compulsory (s.correct _)).2 _ core
  refine ⟨fun i k => ?_,test⟩
  rw [result,decide_eq_true_iff]
  exact (test i).2 _ (sub k)

theorem outside_core (core : Core p T) (alone : Alone p T c z) (free : z∉forcedSet p) :
    ∃ U, Core p U ∧ z∉U ∧ ∃ r∈U, r∉T ∧ ¬demand p c r := by
  obtain ⟨U,h,off⟩ := avoid_optional (core.typed _ alone.1) free
  have witness : ∃ r∈U, ¬demand p c r := by
    by_contra! all
    exact h.whole ⟨_,alone.2.1,fun _ m => all _ (Finset.mem_toList.mp m)⟩
  obtain ⟨r,m,bad⟩ := witness
  exact ⟨U,h,off,r,m,fun w => off (((alone.2.2 r w).mp bad) ▸ m),bad⟩

def prefixAt (q : Process m) (p : W) (t : ℕ) :=
  (Trail.log q.writer.fn q.reader.fn p t).tests.toFinset

def Ends (T : Finset W) (n : ℕ) :=
  let p := Shore.page A l
  let z := Trail.failure q.writer.fn q.reader.fn p (n-1)
  let c := Trail.answer q.writer.fn q.reader.fn p (n-1)
  let list := route s e f c
  z∈T ∧ z∉forcedSet p ∧ (∀ i, b.row (e i)≠z) ∧
    Alone p T c z ∧ OnList s e f (T.erase z) list ∧
    (∀ t<n, OnList s e f (prefixAt q p t) list) ∧
    ¬(∃ L, OnList s e f (prefixAt q p n) L) ∧
    ∃ U, Core p U ∧ z∉U ∧ ∃ r∈U, r∉T ∧ ¬demand p c r

set_option maxHeartbeats 800000 in
theorem last_face (out : Output m q (Shore.page A l) n T)
    (after : (forcedSet (Shore.page A l)).card<n) (big : 4096≤(Shore.page A l).length)
    (last : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (lost : SecondExchange.total K15Code.f (result s e f)≠1) :
    Ends s e f T n := by
  let p := Shore.page A l
  let z := Trail.failure q.writer.fn q.reader.fn p (n-1)
  let c := Trail.answer q.writer.fn q.reader.fn p (n-1)
  have lt : n-1<n := by omega
  have item : Alone p T c z := (out.final.rows _ lt).2.1
  have free : z∉forcedSet p := mt (out.phase _ lt).1.mp (by omega)
  have hidden (i) : b.row (e i)≠z := by
    intro eq
    have req := member.mpr (compulsory (s.correct (e i)))
    rw [eq] at req
    exact free req
  have ok := remaining s e f law out.final.core item hidden
  refine ⟨item.1,free,hidden,item,ok,fun t before => ?_,?_,outside_core out.final.core item free⟩
  · have v := (out.final.prefixAt t before.le).2.2
    have sub : prefixAt q p t⊆T.erase z := by
      intro w inList
      refine Finset.mem_erase.mpr ⟨?_,v.sub inList⟩
      obtain ⟨j,h,rfl⟩ := (out.final.mem before.le).mp (List.mem_toFinset.mp inList)
      exact out.final.earlier (by omega) lt
    exact ⟨ok.1,fun i => ⟨(ok.2 i).1,fun r h => (ok.2 i).2 r (sub h)⟩⟩
  rw [prefixAt,out.final.stop]
  exact whole_impossible s e f out.final.core (active s e f big last law lost)

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.last_face
