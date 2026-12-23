import TwinExact

/-! The compulsory shared charge cannot be counted as evidence
against a polynomial algorithm. Remove exactly the price of the
two required maxima, on the actual affirmative right arm. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Built Public)
open Register (Gate)
open JointLink (x0 y0)
open JointLink.Artin (lock tie)
open scoped Classical
noncomputable section

def count (D : Gate) (m : W) :=
  (Reverse.lastSet (Center.atCenter D m) (text m true)).card
def excess (D : Gate) (m : W) := count D m-1
def polynomial (D : Gate) (m : W) (j : ℕ) := JointLink.chart (excess D m) j

variable {g : W → W} {D : Gate} {m : W} {G : Type} [Group G]
def corrected (X F : G) (D : Gate) (m : W) :=
  let A := Center.atCenter D m
  let x := text m true
  (X^(Reverse.lastSet A x).card)⁻¹ * X * F *
    X^(Reverse.firstSet A x).card * (X^2)⁻¹ * F⁻¹

theorem numbers (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (yes : m∈SAT.language) :
    let A := Center.atCenter D m
    let x := text m true
    count D m=excess D m+1 ∧ (Reverse.firstSet A x).card=excess D m+2 ∧
    price g D m=3+2*excess D m := by
  have v := (necessary b s yes).2
  have f := Reverse.original (D:=Center.atCenter D m) (b (text m true)) (s _ _ (arm m true))
  unfold excess count price
  unfold Center.observed at v ⊢
  dsimp only;omega

theorem reduced (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (yes : m∈SAT.language) (X F : G) :
    corrected X F D m=tie ((X^excess D m)⁻¹) F := by
  obtain ⟨q,h,_⟩ := numbers b s yes
  unfold count at q
  unfold corrected
  dsimp only
  rw [q,h,pow_add,pow_add,tie];group

theorem sees (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (yes : m∈SAT.language) (j : ℕ) :
    (corrected x0 (lock x0 y0 j) D m≠1 ↔ 5≤price g D m) ∧
    (polynomial D m j).eval (-4)=(excess D m:ℤ)^2*16^(2^j) ∧
    (polynomial D m j=Polynomial.X+4 ↔ price g D m=3) := by
  let u := x0^excess D m
  let F := lock x0 y0 j
  have conj : corrected x0 F D m=u⁻¹*(tie u F)⁻¹*u := by
    rw [reduced b s yes]
    unfold u tie;group
  have e : corrected x0 F D m=1 ↔ tie u F=1 := by
    rw [conj]
    constructor
    · intro h
      apply inv_eq_one.mp
      calc
        _ = u*(u⁻¹*(tie u F)⁻¹*u)*u⁻¹ := by group
        _ = 1 := by rw [h];group
    intro h;rw [h];group
  have t := (numbers b s yes).2.2
  have z := e.trans (JointLink.witness (excess D m) j).1
  exact ⟨(not_congr z).trans (by omega),JointLink.minus _ _,
    (JointLink.clean _ _).trans (by omega)⟩

theorem baseline (b : ∀ x, Built x (g x)) (yes : m∈SAT.language) :
    (∀ (H : Type) [Group H] (X F : H), corrected X F (Center.issued paths) m=1) ∧
    (∀ j, Reverse.backward x0 (lock x0 y0 j) (Center.atCenter (Center.issued paths) m)
      (text m true) ≠ 1) := by
  have e : price g (Center.issued paths) m=3 := (optimal b yes).2.2
  have law := (numbers b (Center.honest b paths) yes).2.2
  have empty : excess (Center.issued paths) m=0 := by omega
  refine ⟨fun H inst X F => ?_,(linked b yes).2.2.2⟩
  rw [reduced b (Center.honest b paths) yes,empty,pow_zero,tie];group

def obstruction (g : W → W) (j : ℕ) :=
  ∀ D, Public D → Center.safe g paths D →
    ∀ B, ∃ z∈SAT.language, B≤z.length ∧ corrected x0 (lock x0 y0 j) D (Guard.word z)≠1

theorem exact_strength (b : ∀ x, Built x (g x)) (j : ℕ) :
    obstruction g j ↔ P≠NP := by
  rw [←demand_iff b 5 (by decide) (by decide)]
  apply forall_congr'
  intro D;apply forall_congr';intro f
  apply forall_congr';intro s
  apply forall_congr';intro B
  apply exists_congr;intro z
  exact and_congr_right fun _ => and_congr_right fun _ => (sees b s (always z) j).1

end
end KnotRoundTrip.Next.Twin
