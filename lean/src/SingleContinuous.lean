import SingleMode

/-! This deformation is on the full geometric solution complex
of one literal 3-CNF. It changes just its public switch coordinate. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

open Chambers.Geo (Space cube unit corner line along between draw pick round)
open unitInterval
variable {p r k : Space}

def on (z : Bits) (p : Space) : Space := Function.update p (Overall.N z) 1
theorem on_c (z : Bits) : Continuous (on z) := by
  apply continuous_pi
  intro i
  by_cases e : i = Overall.N z
  · subst i;simp [on];exact continuous_const
  simpa only [on,Function.update_of_ne e] using (continuous_apply i : Continuous (fun p : Space => p i))

theorem changed (z : Bits) (p : Space) (t : I) {i : ℕ} (h : i≠Overall.N z) :
    line p (on z p) t i=p i := by
  change (1-t.val)*p i+t.val*on z p i=_
  rw [on,Function.update_of_ne h]
  ring
theorem stays (h : p∈cube (formula z)) (t : I) : line p (on z p) t∈cube (formula z) := by
  have v : Chambers.Geo.unit (on z p) := by
    intro i
    by_cases e : i = Overall.N z
    · subst i;simp [on]
    rw [on,Function.update_of_ne e];exact h.1 i
  obtain ⟨u,g⟩ := along h.1 v t
  refine ⟨u,fun a q => ?_⟩
  let w := set z (pick p (Overall.N z)) a
  have e : corner p w := by
    intro i
    by_cases l : i = Overall.N z
    · subst i;rw [show w (Overall.N z)=pick p (Overall.N z) from at_mode _ _ _]
      exact round p _
    rw [show w i=a i from away l,←changed z p t l]
    exact q _
  have f := h.2 w e
  cases y : a (Overall.N z) with
  | false =>
    have s : p (Overall.N z)≠1 := by
      intro k
      have m := g _ (show p (Overall.N z) = on z p (Overall.N z) from
        k.trans (by simp [on]))
      exact Bool.false_ne_true (y.symm.trans ((q _).2 (m.trans k)))
    have r : w=a := by
      unfold w set
      rw [show pick p (Overall.N z)=a (Overall.N z) from (decide_eq_false s).trans y.symm]
      exact Function.update_eq_self _ _
    exact r ▸ f
  | true =>
    have l : set z true w=a := by
      unfold w set
      rw [Function.update_idem,←y]
      exact Function.update_eq_self _ _
    exact l ▸ letter f

abbrev Sol (z : Bits) := ↥(cube (formula z))
theorem deformation (z : Bits) :
    ∃ H : I×Sol z → Space, Continuous H ∧
      (∀ u, H u∈cube (formula z)) ∧
      (∀ p, H (0,p)=p.val ∧ H (1,p) (Overall.N z)=1) ∧
      (∀ p t i, i≠Overall.N z → H (t,p) i=p.val i) ∧
      ∀ p : Sol z, p.val (Overall.N z)=1 → ∀ t, H (t,p)=p.val := by
  have c : Continuous (fun u : I × Sol z => u.2.val) :=
    continuous_subtype_val.comp continuous_snd
  refine ⟨fun u => line u.2.val (on z u.2.val) u.1,Flags.line_c c ((on_c z).comp c)
    continuous_fst,fun u => stays u.2.2 u.1,fun p => ⟨_root_.Path.source _,?_⟩,
    fun _ _ _ h => changed _ _ _ h,?_⟩
  · change line p.val (on z p.val) 1 (Overall.N z)=1
    rw [_root_.Path.target,on,Function.update_self]
  intro p h t
  have k : on z p.val=p.val := by
    rw [on,←h,Function.update_eq_self]
  exact funext fun i => (along p.2.1 (show Chambers.Geo.unit (on z p.val) by rw [k];exact p.2.1) t).2
    i (congrFun k.symm i)

end
end KnotRoundTrip.Next.Shore.Apex.Single
