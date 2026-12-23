import OwnCubePressMasks

/-! A chronological release realizes every possible cardinality.
The first one-cell release is compatible only with the full early
budget. Removing one bit instead forces at least half plus one
disagreements in the full row family. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared
open _root_.Weave.Anchored (Rows Accepts)
open Binary (BlindAt)
open Bundle (Process Record)
open Port (Board)
variable {u j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B) {U : Rows}

theorem one_at_most (t : ℕ) : (opened r t).card≤(opened r (t+1)).card+1 := by
  by_cases hit : ∃ i, r.clock i+1=t
  · obtain ⟨i,rfl⟩ := hit
    obtain ⟨step,_⟩ := one_step r i
    rw [step]
    exact Finset.card_insert_le ..
  have same : opened r t = opened r (t+1) := by
    ext i
    have misses : r.clock i+1≠t := fun eq => hit ⟨i,eq⟩
    rw [time_iff,time_iff];omega
  rw [same];omega

theorem locate {d : ℕ} (high : d≤2^(3*u)) :
    ∃ t, (opened r t).card=d ∧ ∀ s<t, d<(opened r s).card := by
  obtain ⟨empty,_,full⟩ := times r
  have low : ∃ t, (opened r t).card≤d := ⟨r.clock r.last+2,by rw [empty,Finset.card_empty];omega⟩
  let t := Nat.find low
  have after : (opened r t).card≤d := Nat.find_spec low
  have before (s) (lt : s<t) : d<(opened r s).card := lt_of_not_ge (Nat.find_min low lt)
  refine ⟨t,le_antisymm after ?_,before⟩
  cases eq : t with
  | zero => rw [full,Finset.card_univ,Fintype.card_fin];exact high
  | succ s =>
    have lt := before s (by omega)
    have step := one_at_most r s
    omega

theorem limit (E b : ℕ) : lowerCost E b≤2^E := by
  unfold lowerCost
  have one := Nat.two_pow_pos b
  have pos := Nat.two_pow_pos E
  split <;> omega

theorem switch_time (blind : BlindAt u) (legal : Accepts U) (L : Layout) (b : ℕ) :
    ∃ t, (opened r t).card=lowerCost (3*u) b ∧
      ∀ s, Realized L U b (opened r s) ↔ lowerCost (3*u) b≤(opened r s).card := by
  obtain ⟨t,time,_⟩ := locate r (limit _ b)
  exact ⟨t,time,fun _ => exact_masks blind legal L b _⟩

theorem start_iff (blind : BlindAt u) (legal : Accepts U) (L : Layout) (b : ℕ) :
    let t := r.clock r.last
    (Realized L U b (opened r (t+2)) ↔ 3*u≤b) ∧
    (Realized L U b (opened r (t+1)) ↔ 3*u≤b) ∧
    Realized L U b (opened r 0) := by
  obtain ⟨empty,one,all⟩ := times r
  dsimp only
  simp only [exact_masks blind legal L,empty,one,all,Finset.card_empty,
    Finset.card_singleton,Finset.card_univ,Fintype.card_fin]
  refine ⟨?_,?_,limit _ b⟩
  all_goals
    by_cases low : b<3*u
    · have gap := Nat.pow_lt_pow_right (by decide : 1<2) low
      rw [lowerCost,ite_eq_left low];omega
    rw [lowerCost,ite_eq_right low];omega

theorem half_plus (pos : 0<u) (blind : BlindAt u) (legal : Accepts U) (L : Layout)
    (b : ℕ) (missing : b<3*u) (s : ℕ) (aligned : Realized L U b (opened r s)) :
    2^(3*u-1)+1≤(opened r s).card := by
  have le := (exact_masks blind legal L b _).mp aligned
  rw [lowerCost,ite_eq_left missing] at le
  have low := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show b≤3*u-1 by omega)
  have step : 2^(3*u-1)*2=2^(3*u) := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤3*u)]
  omega
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.locate
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.switch_time
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.start_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.half_plus
