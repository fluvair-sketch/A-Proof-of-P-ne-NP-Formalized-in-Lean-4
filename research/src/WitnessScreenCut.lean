import WitnessScreenBits
import HistoryNormalize

/-! Whenever the two valid public boards have opposite answers,
every correct full decider on the first one reaches a specific
eight-cell support, at a unique first step. This does not bound
how difficult it is to decide whether the pair has opposite answers. -/
namespace Elevator.Screen
open Complexity Complexity.SAT KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {n t : ℕ} {M : TM n} {T : ℕ → ℕ} {φ : CNF}

def touched (M : TM n) (φ : CNF) (j : ℕ) := ∃ c,
  M.reachesIn j (M.initCfg (board false φ)) c ∧ zone (c.input.head : ℤ)
def firstHit (M : TM n) (φ : CNF) (j : ℕ) := touched M φ j ∧ ∀ l<j, ¬touched M φ l

theorem mandatory (h : φ.Satisfiable) (run : M.DecidesInTime Circuit.closed T)
    (stop : Horizontal.stopped M (board false φ) t) :
    ∃! j, j<t ∧ firstHit M φ j := by
  let x := board false φ
  let y := board true φ
  let s := T x.length
  let P := Multiple.single M s
  have dec := TM.decidesInTimeSpace_of_decidesInTime run
  have yes : x∈Circuit.closed := (language false φ).mpr (fun e => Bool.false_ne_true e.1)
  have no : y∉Circuit.closed := fun e => (language true φ).mp e ⟨rfl,h⟩
  obtain ⟨q,t0,_,r,z,c,_⟩ := run x
  obtain ⟨w,r',z'⟩ := stop
  have eq : t=t0 := Horizontal.unique_time r' r z' z
  have right : Information.correctAt P Circuit.closed x t := by
    rw [Information.correctAt,eq,decide_eq_false (not_not.mpr yes)]
    exact (Multiple.simulation (dec.1 x) r z).trans (by simp [c yes])
  have ex : ∀ _a : Unit, ∃ j, Information.correctAt P Circuit.closed y j := by
    intro _
    obtain ⟨j,_,p⟩ := Multiple.local_step dec x.length y (same_size φ).symm
    exact ⟨j,p⟩
  have different : Information.conflicts Circuit.closed x (fun _ : Unit => y) :=
    fun _ => iff_of_true yes no
  obtain ⟨j,⟨lt,_,seen⟩,_⟩ := Information.must different right ex ()
  have early : touched M φ j := by
    obtain ⟨d,g⟩ := History.earlier_cfg r' lt.le
    have pos : Information.reads P x j=(d.input.head:ℤ) :=
      (Multiple.aligned (dec.1 x) .refl (Multiple.initial M s x) g).pos
    refine ⟨d,g,?_⟩
    rw [←pos]
    exact (actual φ _).mp seen
  have reach : ∃ j, touched M φ j := ⟨j,early⟩
  have before : Nat.find reach<t := lt_of_le_of_lt (Nat.find_min' reach early) lt
  exact ⟨Nat.find reach,⟨before,Nat.find_spec reach,fun _ a => Nat.find_min reach a⟩,
    fun l a => le_antisymm (le_of_not_gt (fun q => a.2.2 _ q (Nat.find_spec reach)))
      (Nat.find_min' reach a.2.1)⟩

end
end Elevator.Screen
#print axioms Elevator.Screen.mandatory
