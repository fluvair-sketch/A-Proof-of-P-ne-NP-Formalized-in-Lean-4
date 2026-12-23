import PNP.Replay
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace OneDirection

open Filter

variable {X : Type}

private theorem existsValue (U : Ultrafilter (X × X)) (f : X → ZMod 2) :
    ∃ b : ZMod 2, ∀ᶠ p in (U : Filter (X × X)), f p.1 - f p.2 = b := by
  apply (Ultrafilter.eventually_exists_iff (f := U)
    (P := fun (b : ZMod 2) (p : X × X) => f p.1 - f p.2 = b)).mp
  exact Eventually.of_forall fun p => ⟨f p.1 - f p.2, rfl⟩

private theorem choose_eq (U : Ultrafilter (X × X)) (f : X → ZMod 2) (b : ZMod 2)
    (h : ∀ᶠ p in (U : Filter (X × X)), f p.1 - f p.2 = b) :
    (existsValue U f).choose = b := by
  obtain ⟨_, ha, hb⟩ := ((existsValue U f).choose_spec.and h).exists
  exact ha.symm.trans hb

/-- The eventual difference of the two evaluations along `U`, as a linear functional. -/
noncomputable def delta (U : Ultrafilter (X × X)) : (X → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun f := (existsValue U f).choose
  map_add' f g := by
    apply choose_eq
    refine ((existsValue U f).choose_spec.and (existsValue U g).choose_spec).mono ?_
    intro p hp
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, hp.1, hp.2]
  map_smul' c f := by
    change (existsValue U (c • f)).choose = c • (existsValue U f).choose
    apply choose_eq
    refine (existsValue U f).choose_spec.mono ?_
    intro p hp
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, hp]

theorem value (U : Ultrafilter (X × X)) (f : X → ZMod 2) (b : ZMod 2)
    (h : ∀ᶠ p in (U : Filter (X × X)), f p.1 - f p.2 = b) : delta U f = b :=
  choose_eq U f b h

theorem kills (U : Ultrafilter (X × X)) (f : X → ZMod 2)
    (h : ∀ᶠ p in (U : Filter (X × X)), f p.1 = f p.2) : delta U f = 0 :=
  value U f 0 (h.mono fun _ hp => sub_eq_zero.mpr hp)

end OneDirection
