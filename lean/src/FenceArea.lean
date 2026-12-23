import FenceCommon

/-! The least instantaneous space profile on the one run, including
output and the full previously written memory. The input is read-only.
The lower bound does not charge a cache hit unless the recorded
crossing separates compatible histories. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

open Elevator.Horizontal (stopped)
open Elevator.History (Profile Uses Resident)
variable {n t m j : ℕ} {M : TM n} {x : W}

def fits (M : TM n) (x : W) (j s : ℕ) :=
  ∀ c, M.reachesIn (j+1) (M.initCfg x) c → Resident c s
def used (M : TM n) (x : W) (j : ℕ) :=
  if h : ∃ s, fits M x j s then Nat.find h else 0
def areaAt (M : TM n) (x : W) (t : ℕ) := ∑ j∈range t, (used M x j+1)

theorem reserved (h : stopped M x t) : Uses M x t := by
  intro c r
  have z := limit h le_rfl c r
  exact ⟨z.1.1,z.2⟩

theorem minimal (h : stopped M x t) :
    Profile M x t (used M x) ∧
    (∀ s, Profile M x t s → ∀ j<t, used M x j≤s j) ∧
    areaAt M x t≤t*(t+1) := by
  have p := Elevator.History.constant_profile (reserved h) t
  have u (j) (e : j<t) : ∃ s, fits M x j s := ⟨t,p j e⟩
  have v (s) (b : Profile M x t s) (j) (e : j<t) : used M x j≤s j := by
    rw [used,dite_eq_left (u j e)]
    exact Nat.find_min' _ (b j e)
  refine ⟨fun j e => ?_,v,?_⟩
  · rw [used,dite_eq_left (u j e)]
    exact Nat.find_spec (u j e)
  have l := sum_le_sum (s:=range t) (f:=fun j => used M x j+1) (g:=fun _ => t+1)
    fun j a => Nat.add_le_add_right (v _ p j (mem_range.mp a)) _
  simpa only [sum_const,card_range,smul_eq_mul,areaAt] using l

def required (M : TM n) (u : Row m) :=
  let x := panel u u
  ∀ t, stopped M x t →
    14*m^2 < (Multiple.constant M+1)*areaAt M x t ∧
    (∀ s, Profile M x t s → 14*m^2 < (Multiple.constant M+1)*∑ j∈range t,(s j+1)) ∧
    ∀ s, Uses M x s → 14*m^2 < (Multiple.constant M+1)*(t*(s+1))

theorem dynamic {u : Row m} (v : heavy M u) : required M u := by
  intro t h
  refine ⟨v t h _ (minimal h).1,v t h,fun s p => ?_⟩
  have e := v t h _ (Elevator.History.constant_profile p t)
  rwa [sum_const,card_range,smul_eq_mul] at e

theorem demanding :
    ∃ a : ∀ m, Row m, ∀ r (M : TM r), ∃ n, ∀ m≥n, solves M m →
      required M (a m) := by
  obtain ⟨a,h⟩ := shared
  refine ⟨a,fun r M => ?_⟩
  obtain ⟨k,s⟩ := h r M
  exact ⟨k,fun m l p => dynamic (s m l p)⟩

end
end KnotRoundTrip.Next.Fence
