import Selector
import RawWire
import Routes
import StartWindow
import Invariant

/-! # A fixed double switch, exactly one global public calibration question

Both directions are uniform implications in the native model. A lookup
in the raw wire is an ordinary P predicate. The stronger panel includes
both individual colorings after every word of up to k actions. No short
odd trace remains there at large k. Existence of a surviving long one is
not established without a premise.
-/
namespace Bridge
open Book QuotientWalk Observation RawWire PNP LivePairs LiveFork FixedTests
open scoped Classical
noncomputable section

theorem solver_iff : PrefixLanguage.language ∈ Complexity.P ↔ Uniform := by
  constructor
  · intro hp
    obtain ⟨_,color⟩ := Selector.realized hp
    exact uniform_iff.mpr (base_to_wire color)
  · intro ok
    by_contra no
    obtain ⟨k,c⟩ := uniform_iff.mp ok
    exact StartWindow.blocks (r1_language.mpr no) k (wire_to_panel c)

theorem raw_iff : ArithmeticTransfer.SourceTransfer ↔ ¬ Uniform := by
  rw [r1_language,solver_iff]

theorem raw_odd : ArithmeticTransfer.SourceTransfer ↔ ∀ k, Odd machine (names k) := by
  simp only [raw_iff,uniform_iff,not_exists,iff_odd]

theorem panel_iff : ArithmeticTransfer.SourceTransfer ↔ ∀ k, Odd machine (panel k) := by
  constructor
  · exact fun src k => (iff_odd _ _).mp (StartWindow.blocks src k)
  · intro all
    apply raw_iff.mpr
    intro ok
    obtain ⟨k,c⟩ := uniform_iff.mp ok
    exact (iff_odd _ _).mpr (all k) (wire_to_panel c)

theorem no_fixed_pattern {k : ℕ} {v : Label × Windows.Scan} {w : List Bool}
    (p : Walk machine (panel k) v w v) (h : w.length%2=1) : k < 2*w.length :=
  Windows.long machine p h

/-- Both original queries have witnesses, with incompatible forced moves.
We then use the left child of each to build the two tapes. The disagreement
of the two children is decided by parity of ACTUAL paths between starts. -/
def Crossing (k : ℕ) := ∃ p r : Query, Forced p false ∧ Forced r true ∧
    (∀ b, panel k (startAt (child p false) b) = panel k (startAt (child r false) b)) ∧
    ∃ u v : List Bool,
      Routes.Phys (startAt (child p false) false) u (startAt (child p false) true) ∧
      Routes.Phys (startAt (child r false) false) v (startAt (child r false) true) ∧
      u.length%2=1 ∧ v.length%2=0

theorem cross (src : ArithmeticTransfer.SourceTransfer) (k : ℕ) : Crossing k := by
  obtain ⟨p,q,l,r,e⟩ := StartWindow.collision src k
  obtain ⟨u,a,odd,_⟩ := Routes.odd ((l.2 false).mpr rfl)
  obtain ⟨v,b,even,_⟩ := Routes.even (q:=child q false) (fun h => Bool.false_ne_true ((r.2 false).mp h))
  exact ⟨p,q,l,r,e,u,v,a,b,odd,even⟩

/-- No interior collisions on the long paths have to be assumed. -/
theorem splice {k : ℕ} (coupled : Crossing k) :
    ∃ x w, Walk machine (panel k) x w x ∧ w.length%2=1 ∧ k < 2*w.length := by
  obtain ⟨p,q,_,_,e,u,v,h,g,a,b⟩ := coupled
  have f := Routes.project h (panel k)
  have r := Routes.project g (panel k)
  rw [e false,e true] at f
  have path := join f (reverse r)
  have len : (u++v.reverse).length%2=1 := by rw [List.length_append,List.length_reverse];omega
  exact ⟨_,_,path,len,no_fixed_pattern path len⟩

theorem two_junctions : ArithmeticTransfer.SourceTransfer ↔ ∀ k, Crossing k := by
  refine ⟨cross,fun h => panel_iff.mpr fun k => ?_⟩
  obtain ⟨x,w,p,o,_⟩ := splice (h k)
  exact ⟨x,w,p,o⟩

/-- Even if one gives the algorithm the individual colors themselves, a
correct answer for both on one table is equivalent to calibration. -/
theorem separate (b : Bool) (k : ℕ) :
    ∃ d : Label × Windows.Scan → Bool, ∀ x,
      d (panel k (machine.J b x)) ≠ d (panel k x) := by
  refine ⟨fun y => y.2 [] b,fun x => ?_⟩
  simp only [panel,Windows.name,Windows.scan,List.length_nil,Nat.zero_le,ite_true,OddTrace.run,
    List.foldl_nil]
  exact machine.shade b x
end
end Bridge
