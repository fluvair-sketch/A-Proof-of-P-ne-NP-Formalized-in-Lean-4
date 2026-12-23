import PaperPanel
import PaperBoundary

/-! The global relation does not single out any address. Its
observations are the 64 actual cell truths on every valid address.
The positive diagonal identifies address validity. Nothing here
requires that an address have two bits or that the input be linked. -/
namespace Elevator.Paper.Spectrum
open Complexity LivePairs FixedTests SecondExchange BarrierRoundTrip
open Weave.OddCube (Corner origin)
open scoped Classical
noncomputable section

def occupies (y a : W) (i j : Corner) :=
  Static.valid y a ∧ yes (cell (Static.base y) (Static.main a) (e i) (e j))
def Same (y z : W) := ∀ a i j, occupies y a i j ↔ occupies z a i j

theorem equivalence : Equivalence Same :=
  ⟨fun _ _ _ _ => Iff.rfl,fun p _ _ _ => (p _ _ _).symm,
    fun p q _ _ _ => (p _ _ _).trans (q _ _ _)⟩

variable {y z a : W}
theorem legal (h : Same y z) (a : W) : Static.valid y a ↔ Static.valid z a := by
  have d (x : W) : occupies x a origin origin ↔ Static.valid x a :=
    ⟨And.left,fun v => ⟨v,_,v.2.2 _⟩⟩
  rw [←d,←d,h]

theorem cells (h : Same y z) (v : Static.valid y a) (i j : Circuit.I) :
    yes (cell (Static.base y) (Static.main a) i j) ↔
    yes (cell (Static.base z) (Static.main a) i j) := by
  obtain ⟨r,rfl⟩ := e.surjective i
  obtain ⟨s,rfl⟩ := e.surjective j
  exact ⟨fun p => ((h a r s).mp ⟨v,p⟩).2,
    fun p => ((h a r s).mpr ⟨(legal h _).mp v,p⟩).2⟩

theorem scalar (h : Same y z) (v : Static.valid y a) :
    Static.value (Static.base y) a=Static.value (Static.base z) a := by
  have same : truthRow (Static.base y) (Static.main a)=truthRow (Static.base z) (Static.main a) := by
    funext i j
    exact decide_eq_decide.mpr (cells h v (e i) (e j))
  rw [Static.value,Static.value,same]

theorem move (h : Same y z) (c : Circuit.completeAt y a) : Circuit.completeAt z a := by
  have v := (legal h _).mp c.1
  apply (Circuit.cuts v).2.2.2.mpr
  rintro w ⟨i,j,t⟩
  obtain ⟨u,p⟩ := (cells h c.1 i j).mpr ⟨w,t⟩
  exact (Circuit.position v _ _ t).mpr ((Circuit.position c.1 _ _ p).mp
    ((Circuit.cuts c.1).2.2.2.mp c u ⟨i,j,p⟩))

theorem address (h : Same y z) (a : W) :
    Circuit.completeAt y a ↔ Circuit.completeAt z a :=
  ⟨move h,move (equivalence.symm h)⟩

theorem decision (h : Same y z) : y∈Circuit.closed ↔ z∈Circuit.closed :=
  exists_congr (address h)

theorem both (h : Same y z) (v : Static.valid y a) :
    Circuit.twoSides y a ↔ Circuit.twoSides z a := by
  have e := ((Circuit.at_address v).1.symm.trans (address h a)).trans
    (Circuit.at_address ((legal h a).mp v)).1
  exact not_iff_not.mp e

theorem phase (h : Same y z) (v : Static.valid y a) (b : Bool) :
    Circuit.seen y a b ↔ Circuit.seen z a b := by
  have eq (x : W) (u : Static.valid x a) :
      Circuit.twoSides x a ↔ Circuit.seen x a true :=
    ⟨fun f => f true,fun p i => by cases i;exact Circuit.base_seen u;exact p⟩
  have v' := (legal h a).mp v
  cases b
  · exact iff_of_true (Circuit.base_seen v) (Circuit.base_seen v')
  · exact (eq _ v).symm.trans ((both h v).trans (eq _ v'))

theorem reverse {G : W → W} (g : Circuit.Compile G) (h : Same y z)
    (v : Static.valid y a) (b : Bool) (p : Circuit.Port) :
    Stars.live (G y) (Circuit.key a b p) ↔ Stars.live (G z) (Circuit.key a b p) := by
  rw [Circuit.physical g v,Circuit.physical g ((legal h a).mp v),phase h v]

theorem no_spare (x : W) (agree : Boundary.sameTask x) :
    Same (Boundary.before x) (Boundary.after x) := by
  let f := Screen.base x
  have unsat : ¬f.Satisfiable := mt (Screen.holds x).mp ((Boundary.label x).mp agree)
  have shape (b : Bool) (a : W) (i j : Corner) :
      occupies (Screen.board b f) a i j ↔ a.length=2 ∧ j=i := by
    have valid : Static.valid (Screen.board b f) a ↔ a.length=2 :=
      ⟨fun h => ((Screen.shape b f).2 a).mp h.1,fun l => (Screen.table b f l).1⟩
    rw [occupies,valid]
    apply and_congr_right
    intro len
    have v := valid.mpr len
    have done := (Screen.table b f len).2.2.1.mpr (fun p => unsat p.2)
    have sq := ((Circuit.named_at _ _).mp done).2
    exact ((sq.1 (e i)).2 (e j)).trans e.injective.eq_iff
  exact fun a i j => (shape false a i j).trans (shape true a i j).symm

theorem contrast (x : W) :
    Same (Boundary.before x) (Boundary.after x) ↔ x∉SAT.language :=
  (Iff.intro (fun h => decision h) (no_spare x)).trans (Boundary.label x)

end
end Elevator.Paper.Spectrum
#print axioms Elevator.Paper.Spectrum.scalar
#print axioms Elevator.Paper.Spectrum.reverse
#print axioms Elevator.Paper.Spectrum.contrast
