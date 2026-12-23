import CubeCanonical

/-! Refuters can also be chosen extensionally. This removes the
presentation dependence exhibited by the copy experiment, but not the
forced disagreement at an actual shared premise. -/
namespace KnotRoundTrip.Next.Saturation.Canonical
open Complexity BarrierRoundTrip ReturnSearch Feedback.Native
open scoped Classical
noncomputable section
variable {q : Polynomial ℕ} {p c d r : W}

def chooseRow (q : Polynomial ℕ) (s : W) :=
  if s∈polyExistsLang q Shore.bodyᶜ then first q Shore.bodyᶜ s else []

theorem selected (e : Complexity.P=Complexity.NP) (h : Drop.Contract q) : chooseRow q∈FP := by
  have check : polyExistsLang q Shore.bodyᶜ∈Complexity.P := e.symm ▸ exists_bound q (P_compl h.cheap)
  have test : FPPred (fun s => s∈polyExistsLang q Shore.bodyᶜ) := exists_decisionFn_of_mem_P check
  exact test.ite_mem_FP (fast e q (P_compl h.cheap)) (constFn_mem_FP [])

theorem refutes (h : Drop.Contract q) (v : p∈Shore.dom) :
    valid q Shore.bodyᶜ (pair p c) r ↔ ¬demand p c r := by
  have w (n : ¬demand p c r) : r.length=Shore.width p :=
    Classical.byContradiction fun e => n (h.off p c r v e)
  exact ⟨And.right,fun k => ⟨(w k).trans_le (Drop.typed h p c),k⟩⟩

theorem some_iff (h : Drop.Contract q) (v : p∈Shore.dom) :
    pair p c∈polyExistsLang q Shore.bodyᶜ ↔ ¬Coast.Good Shore.body Shore.width p c := by
  rw [mem_polyExistsLang]
  constructor
  · rintro ⟨r,_,a⟩ g
    have l : r.length=Shore.width p := Classical.byContradiction fun e => a (h.off p c r v e)
    exact a (g r l)
  intro bad
  by_contra none
  apply bad
  intro x w
  exact Classical.byContradiction fun a => none ⟨x,(refutes h v).mpr a⟩

theorem honest (h : Drop.Contract q) : Crossing.contest (chooseRow q) := by
  intro p v c
  refine ⟨fun bad => ?_,fun k g => k.2 (g _ k.1)⟩
  have yes := (some_iff h v).mpr bad
  have a := valid_value (show ∃ r, valid q Shore.bodyᶜ (pair p c) r from yes)
  have n := (refutes h v).mp a
  rw [chooseRow,ite_eq_left yes]
  exact ⟨Classical.byContradiction fun e => n (h.off p c _ v e),n⟩

def extensional (R : W → W) := ∀ p∈Shore.dom, ∀ c d : W,
    Copy.sameTests p c d → defend R p c=defend R p d

theorem respects (h : Drop.Contract q) : extensional (chooseRow q) := by
  intro p v c d same
  by_cases g : Coast.Good Shore.body Shore.width p c
  · have t : Coast.Good Shore.body Shore.width p d := fun r w => (same r).mp (g r w)
    have x := mt (some_iff h v).mp (not_not.mpr g)
    have y := mt (some_iff h v).mp (not_not.mpr t)
    rw [defend,defend,chooseRow,chooseRow,ite_eq_right x,ite_eq_right y]
  have t : ¬Coast.Good Shore.body Shore.width p d := fun k =>
    g (fun r w => (same r).mpr (k r w))
  have x := (some_iff h v).mpr g
  have y := (some_iff h v).mpr t
  rw [defend,defend,chooseRow,chooseRow,ite_eq_left x,ite_eq_left y]
  have move (a : W) : valid q Shore.bodyᶜ (pair p c) a ↔ valid q Shore.bodyᶜ (pair p d) a :=
    (refutes h v).trans ((not_congr (same a)).trans (refutes h v).symm)
  exact restriction (fun r n => mt (same r).mpr n) (fun r => (move r).mp)
    ((move _).mpr (valid_value (show ∃ r, valid q Shore.bodyᶜ (pair p d) r from y)))

theorem normalized_reader (e : Complexity.P=Complexity.NP) :
    ∃ R∈FP, Crossing.contest R ∧ extensional R := by
  obtain ⟨q,h⟩ := Shore.contract
  exact ⟨_,selected e h,honest h,respects h⟩

end
end KnotRoundTrip.Next.Saturation.Canonical
