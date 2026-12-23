import JoinedMenu
import CrossRank

/-! # The rank test must compare *different* compiled boards

One bit per board can follow a different character on each board. The
cross-board spans below are therefore computed only after each formula
has been rebuilt and observed independently. -/
namespace AcrossBoards
open GateSelf WalshCube TraceSum FiberEnergy CrossRank JoinedMenu
open LivePairs LastSplit PivotFiber PNP
open scoped Classical
noncomputable section
variable {r k : ℕ} {Y Z : Type}

abbrev Family (r : ℕ) := Vec r → Board r

def Actual (q : Family r) := ∀ u, u ≠ 0 → Fits (q u) u

def seen (q : Family r) (f : Query → Y) (u : Vec r) := observe f (q u)

def rho (q : Family r) (f : Query → Y) := Module.finrank ℚ (fiberSpan (seen q f))

theorem available (r : ℕ) : ∃ q : Family r, Actual q := by
  choose q h using (fun u : Vec r => realized u)
  exact ⟨q,fun u _ => h u⟩

theorem rank_obligation {q : Family r} (actual : Actual q) (f : Query → Y) (g : Query → Z)
    (ok : Suffices (fun x => (f x,g x))) : Fintype.card (Vec r) ≤ rho q f * rho q g := by
  apply card_le_of_fibers
  intro u hu v w e h
  have both : observe (fun x => (f x,g x)) (q u) v = observe (fun x => (f x,g x)) (q u) w :=
    by
      obtain ⟨e₀,e₁⟩ := Prod.mk.inj e
      obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
      unfold observe
      dsimp only
      rw [e₀,e₁,h₀,h₁]
  exact (unit_iff _ _).mp (protected_energy ok (actual u hu)) v w both

theorem critical_rank {q : Family r} (actual : Actual q) {s : List TriangleSimulation.Probe}
    {t : TriangleSimulation.Probe} (h : Last k s t) :
    Fintype.card (Vec r) ≤ rho q (before k s) * rho q (single t) :=
  rank_obligation actual _ _ (after_suffices h)

/-- The strict inequality locates an actual low-energy direction on its OWN board.
It does not require the live index to minimize an energy table. -/
theorem locate {q : Family r} (f : Query → Y) (g : Query → Z)
    (low : rho q f * rho q g < Fintype.card (Vec r)) :
    ∃ u : Vec r, u ≠ 0 ∧ energy (observe (fun x => (f x,g x)) (q u)) u < 1 := by
  by_contra no
  apply (not_le_of_gt low)
  apply card_le_of_fibers
  intro u hu v w e h
  by_contra diff
  have both : observe (fun x => (f x,g x)) (q u) v = observe (fun x => (f x,g x)) (q u) w :=
    by
      obtain ⟨e₀,e₁⟩ := Prod.mk.inj e
      obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
      unfold observe
      dsimp only
      rw [e₀,e₁,h₀,h₁]
  exact no ⟨u,hu,(less_iff _ _).mpr ⟨v,w,both,diff⟩⟩

/-- A sufficient crossing test that depends only on the raw observation
functions on the chosen family, not an assumed small decoder circuit. -/
theorem physical_clash {q : Family r} (actual : Actual q) (f : Query → Y) (g : Query → Z)
    (low : rho q f * rho q g < Fintype.card (Vec r)) :
    ∃ u v w, u ≠ 0 ∧ observe (fun x => (f x,g x)) (q u) v =
      observe (fun x => (f x,g x)) (q u) w ∧ ∀ b, opp (q u v b,q u w b) := by
  obtain ⟨u,hu,small⟩ := locate f g low
  obtain ⟨v,w,eq,op⟩ := clash (actual u hu) small
  exact ⟨u,v,w,hu,eq,op⟩
end
end AcrossBoards
