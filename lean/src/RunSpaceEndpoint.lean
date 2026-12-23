import HistoryMachines
import HistoryNormalize

/-!
One sequence of public boards works eventually for every correct
deterministic library TM. The space profile is chosen on just the
one actual history, after fixing the input. The input head is free.
-/
namespace Elevator.History
open Complexity Finset KnotRoundTrip.Next Wall
open scoped Classical
noncomputable section
variable {n k : ℕ} {M : TM n} {T : ℕ → ℕ} {u : Inside.Data k}

def Required (M : TM n) (u : Inside.Data k) :=
  ∀ t, Horizontal.stopped M (Wall.input u u) t →
    (∀ s, Profile M (Wall.input u u) t s →
      32*k^7 < (Multiple.constant M+1)*∑ j ∈ range t, (s j+1)) ∧
    ∀ s, Uses M (Wall.input u u) s →
      32*k^7 < (Multiple.constant M+1)*(t*(s+1))

theorem transfer (h : M.DecidesInTime Circuit.closed T)
    (long : Long (canonical (indexFor h)) u) (pos : 0<k) :
    Required M u := by
  let D := canonical (indexFor h)
  have coef : Multiple.constant D.tm=Multiple.constant M := unchanged_constant M
  intro t done
  have stop : Horizontal.stopped D.tm (Wall.input u u) t := unchanged_time done
  have eq := (D.physical k u t).mp stop
  have main (s : ℕ → ℕ) (prof : Profile M (Wall.input u u) t s) :
      32*k^7 < (Multiple.constant M+1)*∑ j ∈ range t, (s j+1) := by
    have cost : Profile D.tm (Wall.input u u) t s := unchanged_space done prof
    rw [eq] at cost ⊢
    have z := area D u long pos cost
    rwa [coef] at z
  refine ⟨main,fun s use => ?_⟩
  have w := main _ (constant_profile use t)
  rwa [sum_const,card_range,smul_eq_mul] at w

theorem universal :
    ∃ x : ∀ k, Inside.Data k, ∀ n (M : TM n), Correct M Circuit.closed →
      ∃ K, ∀ k≥K, Wall.input (x k) (x k)∈Circuit.closed ∧ Required M (x k) := by
  obtain ⟨x,p⟩ := shared
  refine ⟨x,fun n M ok => ?_⟩
  obtain ⟨_,h⟩ := clock ok
  obtain ⟨a,b⟩ := p (indexFor h)
  refine ⟨a+6,fun k big => ⟨(Wall.language _ _).mpr rfl,?_⟩⟩
  exact transfer h (b k (by omega) (late _ (by omega) (by omega))) (by omega)

end
end Elevator.History
#print axioms Elevator.History.universal
