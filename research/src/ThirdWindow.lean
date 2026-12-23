import ThirdSplit
import ThirdUse

/-! There is a long interval, not just a point, where deciding
whether an opposing continuation is still possible on canonical
inputs is equivalent to the source problem. The machine is allowed
its whole previous history, working memory, and the actual read. -/
namespace Elevator.Third.Window
open Complexity Complexity.SAT BarrierRoundTrip Tail
open scoped Classical
noncomputable section
variable {n j p : ℕ} {M : TM n} {f : CNF}

def middle (x : Bits) := x.length/2
def interval (x : Bits) (p : ℕ) := middle x≤p ∧ p<x.length-63

theorem long (f : CNF) :
    interval (base f) (middle (base f)) ∧ 0<middle (base f) ∧
    middle (base f)+((base f).length/2-63)≤cut f := by
  have e := (size_gap f).1
  obtain ⟨l,_⟩ := bounds f
  unfold interval middle
  omega

theorem alive_iff (range : interval (base f) p) :
    p<Depth.depth regular Circuit.closed (base f) ↔ f.Satisfiable := by
  obtain ⟨h,_,e⟩ := dichotomy f
  obtain ⟨a,b⟩ := range
  constructor
  · exact fun l => e.mp (a.trans_lt l)
  · intro s;rw [h.mp s];exact b

theorem crossing (hit : arrival M (base f) p j) (range : interval (base f) p) :
    Depth.net regular Circuit.closed (base f) M j ↔ f.Satisfiable := by
  rw [Depth.at_gate _ _ _ _ hit,alive_iff range]

/-- Uniformly over paths with arbitrarily many revisits between
first arrivals. The predicate does not require reading a specific new cell. -/
theorem window (atTime : interval (base f) (Depth.reached M (base f) j)) :
    Depth.net regular Circuit.closed (base f) M j ↔
      ((base f)∉Circuit.closed ∧ ∀ a : Bits, a.length=2 →
       internal (base f) a ∧ escapes (base f) a) := by
  rw [Depth.exact_limit,alive_iff atTime]
  constructor
  · exact fun sat => ⟨closed_no sat,fun a l => ⟨(phase sat a l).1,(phase sat a l).2.1⟩⟩
  · rintro ⟨v,_⟩
    exact Classical.byContradiction fun no => v ((Screen.language _ _).mpr fun t => no t.2)

def visible (M : TM n) (x : Bits) :=
  Depth.net regular Circuit.closed x (Cache.machine M) (middle x)

theorem halfway (M : TM n) (f : CNF) : visible M (base f) ↔ f.Satisfiable :=
  crossing (Cache.first M _ (Nat.div_le_self _ 2)).1 (long f).1

theorem plain (M : TM n) (f : CNF) : visible M (base f) ↔ base f∉Circuit.closed := by
  rw [halfway,base,Screen.language]
  simp

/-- NP completeness is for the language on unrestricted *source
codes*. On the public words this is a hardness result on a promise. -/
def status (M : TM n) : Language := {z | visible M (Screen.printed true z)}

theorem status_hard (M : TM n) :
    status M=SAT.language ∧ NPComplete (status M) := by
  have e : status M=SAT.language := by
    ext z
    exact (halfway M (Screen.base z)).trans (Screen.holds z)
  exact ⟨e,by rw [e];exact SAT.NPComplete_language⟩

def monitor (M : TM n) := ∃ H∈P, ∀ f, base f∈H ↔ visible M (base f)

theorem monitor_iff (M : TM n) : monitor M ↔ P=NP := by
  constructor
  · rintro ⟨H,p,h⟩
    have red : SAT.language ≤ₚ H := by
      refine ⟨_,Screen.uniform true,fun x => ?_⟩
      exact ((h (Screen.base x)).trans ((halfway M _).trans (Screen.holds x))).symm
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (red.mem_P p)
  · intro collapse
    exact ⟨Circuit.closedᶜ,P_compl (Circuit.fixed_level.2.1.mpr collapse),
      fun f => (plain M f).symm⟩

theorem replay (M : TM n) :
    PNP.ArithmeticTransfer.SourceTransfer ↔ ¬monitor M :=
  Positive.Lap.r1_strength.trans (not_congr (monitor_iff M).symm)

end
end Elevator.Third.Window
#print axioms Elevator.Third.Window.window
#print axioms Elevator.Third.Window.status_hard
#print axioms Elevator.Third.Window.replay
