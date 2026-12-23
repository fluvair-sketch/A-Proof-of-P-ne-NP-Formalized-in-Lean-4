import KnotTime
import LapClosure
import Complexitylib.Mathlib.NatBits

/-! One fixed *linear* deadline, even the exact first halt on the lookup
traces, does not make a family of finite tests uniform. The machine and
its number of states still depend on the finite horizon. -/
namespace KnotRoundTrip.Time
open Complexity Complexity.TM.FinsetDomain
open BarrierRoundTrip BarrierRoundTrip.Positive BarrierRoundTrip.Positive.Lap
open Stars (W)
open scoped Classical
noncomputable section

def inputs (k : ℕ) := keySet k (fun _ => True)
def reply (k : ℕ) := cut ideal (inputs k)
def machine (k : ℕ) := lookupTM ideal (inputs k)
def budget (m : ℕ) := 3*m+13
def horizon (n : ℕ) := 4*n+8

theorem match_on {k : ℕ} {z : W} (h : z.length ≤ k) : reply k z=ideal z :=
  ite_eq_left (mem_keySet.mpr ⟨h,trivial⟩)

theorem length (z : W) : (ideal z).length ≤ 2*z.length+10 := by
  have sz := pairSnd_length_le z
  unfold ideal answerWith
  dsimp only
  split
  · next ok =>
    have w := ok.1.1
    exact (Positive.size ok).trans (by omega)
  · split
    · next c =>
      have ok := (self_test _ _).mpr c
      rw [self,pairSnd_pair] at ok
      exact (Positive.size ok).trans (by have := c.1; omega)
    · simp

theorem on_time (k : ℕ) : (machine k).ComputesInTime (reply k) budget := by
  rw [TM.computesInTime_iff_forall_producesInTime]
  intro z
  apply (physical ideal (inputs k) z _).mpr
  have h := length z
  unfold cut budget
  split
  · omega
  · simp only [List.length_nil]; omega

/-- Terminal observations include every possible timer value and every
output. The comparison target is a numerical trace, not an assumed TM. -/
def trace (z w : W) (t : ℕ) : Prop := w=ideal z ∧ z.length+(ideal z).length+3 ≤ t

theorem all_times {k : ℕ} {z : W} (h : z.length≤k) (w : W) (t : ℕ) :
    (machine k).ProducesInTime z w t ↔ trace z w t := by
  have hit : Exact (machine k) z (ideal z) := by
    rw [← match_on h];exact physical _ _ _
  constructor
  · intro v
    have e := TM.ProducesInTime.output_unique v ((hit _).mpr le_rfl)
    exact ⟨e,(hit _).mp (e ▸ v)⟩
  · rintro ⟨rfl,le⟩
    exact (hit _).mpr le

/-- Exponential state space is a property of this constructed family,
not a lower bound on other machines. -/
theorem states (k : ℕ) : 2^k ≤ Fintype.card (machine k).Q := by
  let bits := fun i : Fin (2^k) => Nat.toBitsLE k i.val
  have inside (i) : bits i ∈ (inputs k).prefixes :=
    Finset.mem_prefixes_self (mem_keySet.mpr ⟨(Nat.length_toBitsLE _ _).le,trivial⟩)
  let q := fun i : Fin (2^k) =>
    (LookupState.read (g:=ideal) (S:=inputs k) (bits i) (inside i) : (machine k).Q)
  have inj : Function.Injective q := by
    intro i j eq
    have e : bits i=bits j := LookupState.read.inj eq
    have a := congrArg Nat.fromBitsLE e
    rw [show bits i=Nat.toBitsLE k i.val from rfl,
      show bits j=Nat.toBitsLE k j.val from rfl,
      Nat.fromBitsLE_toBitsLE i.isLt,Nat.fromBitsLE_toBitsLE j.isLt] at a
    exact Fin.ext a
  exact (Fintype.card_fin _).symm.trans_le (Fintype.card_le_of_injective q inj)

theorem correct_small (n : ℕ) :
    Correct (fun x => x.length≤n) (reply (horizon n)) := by
  constructor
  · intro x a ne
    by_cases e : (pair x a).length≤horizon n
    · rw [match_on e] at *
      exact correct_ideal.1 x a ne
    · exact (ne (ite_eq_right (fun m => e (mem_keySet.mp m).1))).elim
  · intro x small a yesAt
    have len := ((accepts (maximum x) a).mp yesAt).1
    have lim : (pair x a).length ≤ horizon n := by
      rw [pair_length,len,Shores.span,horizon]
      omega
    rw [match_on lim]
    exact correct_ideal.2 x trivial _ yesAt

theorem batch (n : ℕ) :
    ∃ f ∈ FP, ∃ M : TM 0, M.ComputesInTime f budget ∧
      (∀ z, Exact M z (f z)) ∧ Correct (fun x => x.length≤n) f ∧
      2^(horizon n) ≤ Fintype.card M.Q ∧
      ∀ x : W, x.length≤n → ∀ a : W, a.length=Shores.span x →
        ∀ w t, M.ProducesInTime (pair x a) w t ↔ trace (pair x a) w t := by
  let k := horizon n
  refine ⟨reply k,ite_mem_finset_mem_FP _ _,machine k,on_time k,physical _ _,
    correct_small n,states k,fun x len a ha w t => all_times ?_ _ _⟩
  rw [pair_length,ha,Shores.span]
  unfold k horizon
  omega

/-- A finite observation may be adaptive. Only its actual footprint
at the ideal *timed* transcript has to be finite. -/
abbrev Transcript := W → W → ℕ → Prop

theorem finite_observer {A : Type*} (test : Transcript → A)
    (fin : ∃ S : Finset W, ∀ T, (∀ z ∈ S, ∀ w t, T z w t ↔ trace z w t) → test T=test trace)
    (n : ℕ) :
    ∃ f ∈ FP, ∃ M : TM 0, M.ComputesInTime f budget ∧
      Correct (fun x => x.length≤n) f ∧ test M.ProducesInTime=test trace := by
  obtain ⟨S,stable⟩ := fin
  let m := n+S.sup List.length
  let k := horizon m
  have ok := correct_small m
  refine ⟨reply k,ite_mem_finset_mem_FP _ _,machine k,on_time k,
    ⟨ok.1,fun x h => ok.2 x (h.trans (Nat.le_add_right _ _))⟩,stable _ ?_⟩
  intro z hz w t
  apply all_times
  have le : z.length ≤ S.sup List.length := Finset.le_sup hz
  unfold k horizon m
  omega

end
end KnotRoundTrip.Time
