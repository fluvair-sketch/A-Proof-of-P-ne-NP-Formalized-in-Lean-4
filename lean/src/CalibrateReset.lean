import CalibrateForecast
import CacheReset
import HistoryResult

/-! A reset which computes a fixed property of the complete board.
The truth is single valued; a literal stored copy suffices. A real
standalone run includes copying and repositioning costs. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

open Cache (machine reports restart physical clock)
def event : Language := {z | Spot.exceptional true z 0}
theorem event_eq : event=Spot.problem true := by
  ext z
  change Spot.exceptional true z 0 ↔ ∃! y, Spot.exceptional true z y
  rw [Spot.identified,Spot.unique,and_iff_right rfl]
theorem hard : NPComplete event := event_eq.symm ▸ Spot.problem_complete true
theorem visible_event (w : W) :
    panel w∈event ↔ w∈SAT.language := by rw [event_eq];exact Spot.active _ _

def reading {r : ℕ} (R : TM r) (T : ℕ → ℕ) :=
  ∀ k (M : TM k) z t c, (machine M).reachesIn t ((machine M).initCfg z) c → z.length+1≤t →
    ∀ b, (reports (TM.retargetInputStarted R) (restart M c R) (T z.length) b ↔
      b=decide (z∈event)) ∧
    (reports (machine R) ((machine R).initCfg z) (clock T z.length) b ↔ b=decide (z∈event))

theorem warm_start {r : ℕ} {R : TM r} {T : ℕ → ℕ} (u : R.DecidesInTime event T) :
    reading R T ∧ (machine R).DecidesInTime event (clock T) ∧ physical (machine R) :=
  ⟨fun _ M _ _ _ h p b => Cache.precise M R u h p b,Cache.decides R u,Cache.schedule R⟩

theorem replay :
    (∃ d r : ℕ, ∃ R : TM r, ∃ T : ℕ → ℕ, BigO T (fun n => 2^n^d) ∧
      R.DecidesInTime event T ∧ reading R T ∧ physical (machine R)) ∧
    ((∃ d r : ℕ, ∃ R : TM r, ∃ T : ℕ → ℕ, BigO T (·^d) ∧
      R.DecidesInTime event T ∧ reading R T ∧ physical (machine R)) ↔ P=NP) := by
  obtain ⟨d,r,R,T,h,g⟩ := Set.mem_iUnion.mp (History.NP_bound hard.1)
  refine ⟨⟨d,r,R,T,g,h,(warm_start h).1,Cache.schedule R⟩,?_,?_⟩
  · rintro ⟨d,r,R,T,p,v,_⟩
    exact hard.2.P_eq_NP_of_mem_P (Set.mem_iUnion.mpr ⟨d,r,R,T,v,p⟩)
  intro e
  have p : event∈P := e.symm ▸ hard.1
  obtain ⟨d,r,R,T,h,g⟩ := Set.mem_iUnion.mp p
  exact ⟨d,r,R,T,g,h,(warm_start h).1,Cache.schedule R⟩

theorem controls :
    (∃ n d : ℕ, ∃ A : TM (n+1), ∃ T : ℕ → ℕ,
      BigO T (·^d) ∧ A.DecidesInTime Elevator.Middle.language T ∧ physical A) ∧
    ((machine Expo.evaluator).DecidesInTime Expo.hard (clock Expo.duration) ∧
      physical (machine Expo.evaluator) ∧ Expo.hard∉P) ∧
    ((∃ n d : ℕ, ∃ A : TM (n+1), ∃ T : ℕ → ℕ,
      BigO T (·^d) ∧ A.DecidesInTime event T ∧ physical A) ↔ P=NP) := by
  exact ⟨(Cache.criterion _).mp Elevator.Middle.in_P,
    ⟨Cache.decides Expo.evaluator Expo.correct,Cache.schedule _,Expo.slow⟩,
    (Cache.criterion _).symm.trans hard.mem_P_iff_P_eq_NP⟩

theorem unchanged_input {k : ℕ} (M : TM k) (s r w : W) (t : ℕ)
    {a b : Cfg k M.Q}
    (u : M.reachesIn t (M.initCfg (Elevator.Middle.compress (raw s w))) a)
    (v : M.reachesIn t (M.initCfg (Elevator.Middle.compress (raw r w))) b) : a=b := by
  rw [indistinguishable] at u v
  exact TM.reachesIn_right_unique u v

theorem repeated {k : ℕ} (M : TM k) (s r w : W) (t : ℕ)
    {a b : Cache.State M}
    (u : (machine M).reachesIn t ((machine M).initCfg (Elevator.Middle.compress (raw s w))) a)
    (v : (machine M).reachesIn t ((machine M).initCfg (Elevator.Middle.compress (raw r w))) b)
    (l : (panel w).length+1≤t) :
    a=b ∧ Cache.saved M (panel w) a ∧
    ∀ k (R : TM k), restart M a R=restart M b R := by
  have e := unchanged_input (machine M) s r w t u v
  rw [indistinguishable] at u
  exact ⟨e,Cache.after M u l,fun _ _ => by rw [e]⟩
end
end KnotRoundTrip.Next.Calibration
