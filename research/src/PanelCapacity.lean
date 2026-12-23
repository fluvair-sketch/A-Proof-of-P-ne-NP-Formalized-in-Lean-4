import PanelSignal
import VLBinarySize

/-! The distinguishing information concerns a whole set of answers. No restriction on running time, uniformity or internal state is used in the lower bounds. The variable-length bound charges the visible length itself. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

open VerifierLift.Inventory
variable {K : Type}
def accurate (D : K → Sheet n) (C : Sheet n → K) := ∀ H, D (C H)=H

theorem full {D : K → Sheet n} {C : Sheet n → K} (ok : accurate D C) :
    Function.Injective C := fun _ _ h => (ok _).symm.trans ((congrArg D h).trans (ok _))

theorem capacity [Fintype K] {D : K → Sheet n} {C : Sheet n → K} (ok : accurate D C) :
    2^(n.choose 3) ≤ Fintype.card K := by
  rw [←sheets]
  exact Fintype.card_le_of_injective C (full ok)

theorem width {b : ℕ} {D : (Fin b → Bool) → Sheet n}
    {C : Sheet n → Fin b → Bool} (ok : accurate D C) : n.choose 3 ≤ b := by
  have v := capacity ok
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at v
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp v
theorem variable_length {D : List Bool → Sheet n} {C : Sheet n → List Bool}
    (ok : accurate D C) : ∃ H, n.choose 3 ≤ (C H).length := by
  by_contra! k
  have p := k (fun _ => false)
  have cut : 0<n.choose 3 := by omega
  let r := n.choose 3-1
  have v (H) : C H ∈ words r := letters.mpr (Nat.le_sub_one_of_lt (k H))
  let f : Sheet n → Census.Short r := fun H => ⟨C H,v H⟩
  have lt : 2^(n.choose 3) ≤ Fintype.card (Census.Short r) :=
    capacity (C:=f) (D:=fun x => D x.val) ok
  unfold Census.Short at lt
  rw [Fintype.card_coe] at lt
  have e := Census.all_card r
  rw [show r+1=n.choose 3 by unfold r;omega] at e
  omega
theorem optimal (L : Layout n m) :
    (∀ H, signal L H=H) ∧
    ∃ (C : Sheet n → Fin (n.choose 3) → Bool) (D : (Fin (n.choose 3) → Bool) → Sheet n),
      accurate D C := by
  let v : Test n ≃ Fin (n.choose 3) := Fintype.equivFinOfCardEq (tests n)
  refine ⟨exact_signal L,fun H => H ∘ v.symm,fun c => c ∘ v,?_⟩
  intro H
  funext i
  simp [Function.comp]
def layer (n r : ℕ) := (Finset.univ : Finset (Test n)).powersetCard r
def characteristic (S : Finset (Test n)) : Sheet n := fun i => decide (i∈S)

theorem fixed_count [Fintype K] {r : ℕ} {D : K → Sheet n}
    {C : Sheet n → K} (ok : ∀ S∈layer n r, D (C (characteristic S))=characteristic S) :
    (n.choose 3).choose r ≤ Fintype.card K := by
  let f : ↥(layer n r) → K := fun S => C (characteristic S.val)
  have h : Function.Injective f := by
    intro s t e
    have p : characteristic s.val=characteristic t.val :=
      (ok _ s.2).symm.trans ((congrArg D e).trans (ok _ t.2))
    apply Subtype.ext
    ext i
    exact decide_eq_decide.mp (congrFun p i)
  have c := Fintype.card_le_of_injective f h
  rw [Fintype.card_coe,layer,Finset.card_powersetCard,Finset.card_univ,tests] at c
  exact c

end
end KnotRoundTrip.Next.Shore.Panel
