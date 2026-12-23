import FWLastStep

/-! Change the order of future failures as freely as possible. Continue
    from a prescribed affordable prefix, and allow completely new codes.
    A maximal set of passed rows then blocks every remaining choice. -/
namespace FinalWeave.LastStep
open Complexity KnotRoundTrip.Next Coast.Native
open Feedback.Native (agrees demand)
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (answer failure log)
open scoped Classical
noncomputable section
variable {p c : Bits} {F H : Bits → Bits} {t : ℕ} {T : Finset Bits}

def maximal (p c : Bits) :=
  c.length ≤ p.length^3 ∧
  ∀ d : Bits, d.length ≤ p.length^3 →
    (∀ r : Bits, r.length=Shore.width p → demand p c r → demand p d r) →
    ∀ r : Bits, r.length=Shore.width p → demand p d r → demand p c r

theorem complete (fee : c.length ≤ p.length^3) :
    ∃ d, maximal p d ∧
      ∀ r : Bits, r.length=Shore.width p → demand p c r → demand p d r := by
  obtain ⟨U,h⟩ := FinalWeave.Cube.pool (Shore.width p)
  let pass := fun d => U.filter (fun r => demand p d r)
  let sets := U.powerset.filter (fun S =>
    pass c ⊆ S ∧ ∃ d : Bits, d.length ≤ p.length^3 ∧ pass d=S)
  have legal (d : Bits) (cost : d.length ≤ p.length^3) (sub : pass c ⊆ pass d) :
      pass d ∈ sets := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),sub,d,cost,rfl⟩
  obtain ⟨S,m,top⟩ := Finset.exists_max_image sets Finset.card
    ⟨pass c,legal c fee (Finset.Subset.refl _)⟩
  obtain ⟨inc,d,small,rfl⟩ := (Finset.mem_filter.mp m).2
  refine ⟨d,⟨small,?_⟩,fun r width yes => (Finset.mem_filter.mp
    (inc (Finset.mem_filter.mpr ⟨(h r).mpr width,yes⟩))).2⟩
  intro a cost keep r width hit
  have sub : pass d ⊆ pass a := by
    intro z mz
    obtain ⟨q,k⟩ := Finset.mem_filter.mp mz
    exact Finset.mem_filter.mpr ⟨q,keep z ((h z).mp q) k⟩
  have eq := Finset.eq_of_subset_of_card_le sub (top _ (legal a cost (inc.trans sub)))
  have u : r ∈ pass a := Finset.mem_filter.mpr ⟨(h r).mpr width,hit⟩
  rw [←eq] at u
  exact (Finset.mem_filter.mp u).2

theorem no_escape (a : Trail.Final F H p (t+1) T) :
    ∃ d, maximal p d ∧ agrees p d (log F H p t).tests ∧
      ¬demand p d (failure F H p t) ∧
      ∀ r : Bits, r.length=Shore.width p → demand p (answer F H p t) r → demand p d r := by
  have old := (terminal a).1
  obtain ⟨d,full,inc⟩ := complete old.1
  have typed := (a.prefixAt t (Nat.le_succ _)).1.typed
  have keep : agrees p d (log F H p t).tests :=
    ⟨full.1,fun r m => inc r (typed r m) (old.2 r m)⟩
  exact ⟨d,full,keep,(terminal a).2.2.1 _ keep,inc⟩

/-- The claimed strict growth, even with completely free replacement,
    is equivalent to a short solution when every affordable code may be
    the starting point. Only already passed original tests are retained. -/
def step_all (p : Bits) :=
  ∀ c : Bits, c.length≤p.length^3 → ¬Crossing.Full p c →
    ∃ d : Bits, d.length≤p.length^3 ∧
      (∀ r : Bits, r.length=Shore.width p → demand p c r → demand p d r) ∧
      ∃ z : Bits, z.length=Shore.width p ∧ ¬demand p c z ∧ demand p d z

theorem step_all_iff (valid : p∈Shore.dom) : step_all p ↔ p∈Shore.Q := by
  constructor
  · intro step
    obtain ⟨c,m,_⟩ := complete (p:=p) (c:=[]) (Nat.zero_le _)
    by_cases good : Crossing.Full p c
    · exact (Shore.original _).mpr ⟨valid,c,m.1,good.2⟩
    obtain ⟨d,cost,keep,z,w,no,yes⟩ := step c m.1 good
    exact (no (m.2 d cost keep z w yes)).elim
  intro yes c _ bad
  obtain ⟨_,d,cost,all⟩ := (Shore.original _).mp yes
  refine ⟨d,cost,fun r h _ => all r h,?_⟩
  by_contra! none
  exact bad ⟨valid,fun r h => Classical.byContradiction (fun no => none r h no (all r h))⟩

end
end FinalWeave.LastStep
#print axioms FinalWeave.LastStep.complete
#print axioms FinalWeave.LastStep.no_escape
#print axioms FinalWeave.LastStep.step_all_iff
