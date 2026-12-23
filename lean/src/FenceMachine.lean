import FenceCuts
import Complexitylib.Models.TuringMachine.Internal

/-! Only the runs on this finite rectangle are required to be
correct. No clock or correctness is assumed elsewhere, no legal
work memory is removed. This adapts the existing Elevator.Wall
crossing proof to the actual shorter, topology-sensitive panel. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

open Elevator.Horizontal (stopped positive flipResult)
open Elevator.History (Profile)
variable {m r : ℕ} {M : TM r}

def solves (M : TM r) (m : ℕ) :=
  ∀ u v : Row m, ∃ (c : Cfg r M.Q) (t : ℕ), M.reachesIn t (M.initCfg (panel u v)) c ∧
    M.halted c ∧ c.output.cells 1=Γ.ofBool (decide (u=v))

theorem from_run {T : ℕ → ℕ} (p : M.DecidesInTime problem T) (t : 0<m) : solves M m := by
  intro u v
  obtain ⟨c,j,_,h,g,l,r⟩ := p (panel u v)
  refine ⟨c,j,h,g,?_⟩
  by_cases e : u=v
  · rw [l ((verdict t u v).mpr e),decide_eq_true e];rfl
  rw [r (mt (verdict t u v).mp e),decide_eq_false e];rfl

theorem limit {x : W} {t S : ℕ} (p : stopped M x t) (q : t≤S)
    (c) (e : M.reaches (M.initCfg x) c) : c.WithinDecisionSpace x.length S := by
  obtain ⟨j,k⟩ := Elevator.History.counted e
  obtain ⟨d,f,h⟩ := p
  have u := (M.reachesIn_le_halt k f h).trans q
  obtain ⟨a,b,v⟩ := M.head_le_of_reachesIn k
  exact ⟨⟨fun i => (v i).trans u,by omega⟩,by omega⟩

structure Tested (M : TM r) (m : ℕ) where
  S : ℕ
  time : Row m → ℕ
  diagonal : ∀ u, positive (Multiple.single M S) (panel u u) (time u)
  off : ∀ u v : Row m, ∀ t, positive (Multiple.single M S) (panel u v) t → u=v
  real : ∀ u j, stopped M (panel u u) j ↔ j=time u
  bound : ∀ u, time u≤S

def prepare (h : solves M m) : Tested M m := by
  choose c t path endAt val using h
  let S := ∑ u, ∑ v, t u v
  have l (u v) : t u v≤S :=
    (single_le_sum (s:=univ) (f:=t u) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
      (single_le_sum (s:=univ) (f:=fun a => ∑ y, t a y) (fun _ _ => Nat.zero_le _) (mem_univ u))
  have p (u v) : stopped M (panel u v) (t u v) := ⟨_,path u v,endAt u v⟩
  have f (u v) := Multiple.simulation (limit (p u v) (l u v)) (path u v) (endAt u v)
  refine ⟨S,fun u => t u u,fun u => ?_,fun u v k q => ?_,fun u j => ?_,fun u => l _ _⟩
  · exact (f u u).trans (by simp [val,Γ.ofBool])
  · by_contra n
    have g := f u v
    rw [val,decide_eq_false n] at g
    exact Bool.false_ne_true (Tape.consistent q g)
  exact ⟨fun ⟨_,a,b⟩ => Elevator.Horizontal.unique_time a (path u u) b (endAt u u),
    fun e => e.symm ▸ p u u⟩

abbrev Tested.P (D : Tested M m) := Multiple.single M D.S

def history (D : Tested M m) (i : Fin (cuts m)) (u : Row m) :=
  Tape.trail D.P (border m i) (D.time u) (D.P.start (panel u u))

theorem independent (D : Tested M m) (i : Fin (cuts m)) :
    Inside.Coding.independent (history D i) := by
  intro u v e
  let Q := flipResult D.P
  have a (x) : Tape.accepts Q (Q.start (panel x x)) (D.time x) :=
    (Elevator.Horizontal.normal D.P _ _).mpr (D.diagonal _)
  unfold history at e
  rw [←Elevator.Horizontal.same_trail D.P (D.P.start (panel u u)),
    ←Elevator.Horizontal.same_trail D.P (D.P.start (panel v v))] at e
  rcases Tape.initial_splice (paste Q u v i) (paste Q v u i) (a u) (a v) e with ⟨j,x⟩|⟨j,x⟩
  · exact D.off u v j ((Elevator.Horizontal.normal D.P _ _).mp x)
  exact (D.off v u j ((Elevator.Horizontal.normal D.P _ _).mp x)).symm

end
end KnotRoundTrip.Next.Fence
