import Atoms
import Ribbon
import Rigidity

/-! # A positive limit set in a predetermined invariant fiber

The source and orbit quantifiers are different. The zero observation is
specified independently of a putative hard instance. It never represents
a live source, but it represents every dead source. Failure of uniform
calibration would put it in the closure of live ones.
-/
namespace Center
open PNP LivePairs LiveFork Book QuotientWalk Observation ZeroFiber Invariant
open OnePoint FixedTests
open scoped Classical
noncomputable section

/-- A fixed pair of ordinary programs on the raw wire which realizes both
orientations cannot exist under the zero-limit hypothesis. -/
theorem fixed_point : ArithmeticTransfer.SourceTransfer ↔
    blank ∈ closure (output '' pos) \ (output '' pos) :=
  closure_iff.trans ⟨fun h => ⟨h,Atoms.no_positive⟩,fun h => h.1⟩

/-- This is the entire possible boundary of the image of positive inputs:
a nonzero limit can encode a non-realized type but cannot be a dead value. -/
theorem outside (q : Query) (a : yes q) : ∃ z : Sensor,
    ∀ r, output r z = true ↔ r=q := Atoms.atom a

/-- The two page numbers themselves are visible even in the coarsest panel.
No proof here relies on hiding the action or hiding the sheet index. -/
theorem visible_number (k : ℕ) (q r : Query) :
    panel k (startAt q false) ≠ panel k (startAt r true) := by
  intro h
  have e : tag (startAt q false) = tag (startAt r true) := congrArg (fun t => t.1.1) h
  rw [(first q false).1,(first r true).1] at e
  cases e

theorem paths (q : Query) : ∃ w, Routes.Phys (startAt q false) w (startAt q true) ∧
    (w.length%2=1 ↔ yes q) := by
  by_cases h : yes q
  · obtain ⟨w,hp,odd,_⟩ := Routes.odd h
    exact ⟨w,hp,iff_of_true odd h⟩
  · obtain ⟨w,hp,even,_⟩ := Routes.even h
    exact ⟨w,hp,iff_of_false (by omega) h⟩

theorem any_path {q : Query} {w : List Bool}
    (path : Routes.Phys (startAt q false) w (startAt q true)) :
    w.length%2=1 ↔ yes q := by
  obtain ⟨c,h⟩ := every q
  exact (Rigidity.path_odd path c h).symm.trans (h.start_pair.trans (semantics q))

/-- A sensor may be silent on most tapes. If it is not silent here, then
it is still a valid local search tool on this input. -/
theorem witness_sensor {q : Query} {z : Sensor} (e : output q z = true) :
    ∃ i < width q, Follow.Ext q (word q i) := by
  obtain ⟨_,_,i,lt,_,cert⟩ := ZeroFiber.get q z e
  exact ⟨i,lt,cert⟩

theorem joint_iff : RawWire.Uniform ↔ ∃ z : Sensor, ∀ q, yes q → output q z = true := by
  refine ⟨universal,?_⟩
  rintro ⟨z,all⟩
  by_contra bad
  obtain ⟨q,live,h⟩ := finite (Bridge.raw_iff.mpr bad) {z}
  exact Bool.false_ne_true ((h z (Finset.mem_singleton_self z)).symm.trans (all q live))

/-- Every finite catalogue can be defeated on the very same nested live
queries which support alternating forced moves. This is an equivalence,
not an existence argument for such a source. -/
theorem recurrent : ArithmeticTransfer.SourceTransfer ↔
    ∃ p : Point, ∀ (s : Finset Sensor) (k m : ℕ), ∃ n, ∃ t : Track.Thread n, ∃ w,
      m ≤ n ∧ Ribbon.Arcs t k w ∧
      ∀ i, Orbit.Close k (t.parent i) p ∧ ∀ z ∈ s, output (t.parent i) z = false := by
  constructor
  · intro src
    obtain ⟨p,land⟩ := Dictionary.recurrent.mp src
    choose lvl hide using kills (Orbit.triple land).2
    refine ⟨p,fun s k m => ?_⟩
    let K := max k (s.sup lvl)
    obtain ⟨n,t,w,len,arcs,near⟩ := Ribbon.make land K m
    have le : k ≤ K := le_max_left _ _
    have simpler {x y : Page} (e : panel K x = panel K y) : panel k x = panel k y := by
      have v : base K x=base K y := congrArg Prod.fst e
      have l : Windows.scan machine K x=Windows.scan machine K y := congrArg Prod.snd e
      have down (a b : PrefixLanguage.Word) (same : TriangleSimulation.signature K a = TriangleSimulation.signature K b) :
          TriangleSimulation.signature k a = TriangleSimulation.signature k b := by
        obtain ⟨d,ok⟩ := TriangleSimulation.signature_refines le
        exact (ok _).symm.trans ((congrArg d same).trans (ok _))
      refine Prod.ext ?_ ?_
      · have e1 : tag x = tag y := congrArg Prod.fst v
        have e2 : view K x.q = view K y.q := congrArg (fun z => z.2.1) v
        have e3 := down (payload x) (payload y) (congrArg (fun z => z.2.2.1) v)
        have e4 := down (wire x) (wire y) (congrArg (fun z => z.2.2.2) v)
        exact Prod.ext e1 (Prod.ext (lower le e2) (Prod.ext e3 e4))
      · funext r a
        change Windows.scan machine k x r a = Windows.scan machine k y r a
        by_cases f : r.length ≤ k
        · have h := congrFun (congrFun l r) a
          simpa only [Windows.scan,ite_eq_left f,ite_eq_left (f.trans le)] using h
        · simp only [Windows.scan,ite_eq_right f]
    refine ⟨n,t,w,len,⟨fun i j b => simpler (arcs.1 i j b),arcs.2.1,
      fun i => le.trans_lt (arcs.2.2.1 i),arcs.2.2.2⟩,?_⟩
    intro i
    refine ⟨fun j g => near i j (g.trans le),fun z mem => hide z _ (near i _ ?_)⟩
    exact (Finset.le_sup (f:=lvl) mem).trans (le_max_right _ _)
  · rintro ⟨p,h⟩
    apply Ribbon.iff_ribbon.mpr
    refine ⟨p,fun k m => ?_⟩
    obtain ⟨n,t,w,l,r,rest⟩ := h ∅ k m
    exact ⟨n,t,w,l,r,fun i => (rest i).1⟩
end
end Center
