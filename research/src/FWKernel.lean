import FWCore
import ThreeBarriers

/-! Axis order and the quantifiers on the old K15 test. A table cell is
true when the candidate passes the check. The designated failing candidate
can vary by check. The result is exact for square single-failure tables. -/
namespace FinalWeave.Kernel
open Weave.OddCube Weave.Cauchy
open KnotRoundTrip.Next.Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

abbrev Panel := LocalNatural.Block
def flip (G : Panel) : Panel := fun j i => G i j
def solved (G : Panel) := ∃ i, ∀ j, G i j = true
def pass (bad : Corner → Corner) : Panel := fun i j => i != bad j

theorem seven (v : Corner) : Odd (fun i : Corner => i != v) := by
  rcases v with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> rfl

theorem forward {f : Filling} (odd : Odd f) (bad : Corner → Corner) :
    LocalNatural.total f (pass bad) = 1 :=
  (LocalNatural.accept_iff odd _).mpr fun j => seven (bad j)

theorem reversed {f : Filling} (odd : Odd f) (bad : Corner → Corner) :
    LocalNatural.total f (flip (pass bad)) = 1 ↔ ¬solved (pass bad) := by
  rw [LocalNatural.accept_iff odd]
  constructor
  · rintro h ⟨i,hi⟩
    have x := h i
    have e : (fun j => flip (pass bad) j i) = (fun _ => true) := funext hi
    rw [e] at x
    exact Bool.false_ne_true (show false = true from x)
  · intro h i
    have onto : Function.Surjective bad := by
      intro y
      by_contra miss
      apply h
      exact ⟨y,fun z => bne_iff_ne.mpr (fun e => miss ⟨z,e.symm⟩)⟩
    have inj := Finite.injective_iff_surjective.mpr onto
    obtain ⟨k,rfl⟩ := onto i
    have e : (fun j => flip (pass bad) j (bad k)) = (fun j => j != k) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [flip,pass,bne_iff_ne,ne_eq,inj.eq_iff]
      exact ⟨Ne.symm,Ne.symm⟩
    rw [e]
    exact seven k

/-- The old three-barrier fold itself, with exactly the old constants. -/
theorem same_kernel (bad : Corner → Corner) :
    SecondExchange.total K15Code.f (pass bad) = 1 ∧
    (SecondExchange.total K15Code.f (flip (pass bad)) = 1 ↔ ¬solved (pass bad)) := by
  rw [← BarrierRoundTrip.ThreeBarriers.same_fold,
      ← BarrierRoundTrip.ThreeBarriers.same_fold]
  exact ⟨forward SecondExchange.odd_k15 bad,reversed SecondExchange.odd_k15 bad⟩

/-- Bind the abstract test to selected native rows, allowing repeats. -/
theorem board_kernel {E : ℕ} (b : CoastlineQ.Own.Port.Board E)
    (e : Corner ↪ PNP.Replay.Slot E) (bad : Corner → Corner) :
    let G : Panel := fun i j =>
      decide (demand b.page (b.codes (e i)).encode (b.row (e (bad j))))
    SecondExchange.total K15Code.f G = 1 ∧
    (SecondExchange.total K15Code.f (flip G) = 1 ↔ ¬solved G) := by
  intro G
  have eq : G = pass bad := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [G,pass,decide_eq_true_iff,cell,bne_iff_ne,ne_eq,b.distinct.eq_iff,
      e.injective.eq_iff]
    exact ⟨Ne.symm,Ne.symm⟩
  rw [eq]
  exact same_kernel bad

/-- Hold one actual code fixed across an arbitrary number of panels.
The other seven rows of this encoding have no contribution. -/
def single (v : Filling) : Panel :=
  fun i j => if i = origin then v j else false
theorem single_test (v : Filling) :
    SecondExchange.total K15Code.f (single v) = 1 ↔ ∀ j, v j = true := by
  rw [← BarrierRoundTrip.ThreeBarriers.same_fold, LocalNatural.accept_iff SecondExchange.odd_k15]
  apply forall_congr'
  intro j
  change Odd (fun i => if i = origin then v j else false) ↔ v j = true
  cases v j <;> rfl

def reading (p c : W) (panel : Corner → W) :=
  SecondExchange.total K15Code.f (single (fun j => decide (demand p c (panel j))))

theorem full_test (p : W) (T : Finset W) :
    fits p T ↔ ∃ c : W, c.length ≤ p.length^3 ∧
      ∀ t : Corner → W, (∀ j, t j ∈ T) → reading p c t = 1 := by
  constructor
  · rintro ⟨c,l,u⟩
    exact ⟨c,l,fun _ a => (single_test _).mpr (fun j => decide_eq_true
      (u _ (Finset.mem_toList.mpr (a j))))⟩
  · rintro ⟨c,l,u⟩
    refine ⟨c,l,fun y hy => ?_⟩
    have h := u (fun _ => y) (fun _ => Finset.mem_toList.mp hy)
    exact of_decide_eq_true ((single_test _).mp h origin)

theorem faces_vs_whole {p : W} {T : Finset W} (g : Core p T) (wide : 8 < T.card) :
    (∀ t : Corner → W, (∀ j, t j ∈ T) → ∃ c : W, c.length ≤ p.length^3 ∧ reading p c t = 1) ∧
    ¬(∃ c : W, c.length ≤ p.length^3 ∧
      ∀ t : Corner → W, (∀ j, t j ∈ T) → reading p c t = 1) := by
  refine ⟨fun t h => ?_,fun u => g.whole ((full_test p T).mpr u)⟩
  let U := Finset.univ.image t
  have sub : U ⊆ T := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact h j
  have bound : U.card ≤ 8 := Finset.card_image_le.trans
    (by simp [Corner,Fintype.card_prod,Fintype.card_bool])
  have small : U ⊂ T := ⟨sub,fun e => wide.not_ge ((Finset.card_le_card e).trans bound)⟩
  obtain ⟨c,l,u⟩ := (full_test p U).mp (g.face U small)
  exact ⟨c,l,u t (fun j => Finset.mem_image_of_mem t (Finset.mem_univ j))⟩

end
end FinalWeave.Kernel
#print axioms FinalWeave.Kernel.same_kernel
#print axioms FinalWeave.Kernel.board_kernel
#print axioms FinalWeave.Kernel.faces_vs_whole
