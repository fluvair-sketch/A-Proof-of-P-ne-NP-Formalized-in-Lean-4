import CubeSaturation
import FWCore

/-! The missing simultaneous quantifier. A tight *common* dialogue,
correct also on a short code in the marked fibre, supplies that very
code as a certificate for the whole set of checks. No negative instance
or minimal core is used in this implication. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity CoastlineQ.Own.Port PNP.Replay
open Feedback.Native
open scoped Classical
noncomputable section
variable {E h r : ℕ} (b : Board E) {R : W → W} {z : W}

def accepts (S : Finset (Slot E)) (z : W) :=
  ∀ i∈S, demand b.page z (b.row i)
def full (z : W) := Coast.Eligible Shore.dom Shore.body Shore.width b.page z

theorem certificate (audit : Crossing.contest R) (d : Dialogue Bool r h)
    (S : Finset (Slot E)) (eq : S.card=2^h*(r+1))
    (onCodes : ∀ i∈S, d.call (b.codes i).encode=defend R b.page (b.codes i).encode)
    (onZ : d.call z=defend R b.page z)
    (price : z.length≤b.page.length^3) (quiet : shadow b z S) (pass : accepts b S z) :
    full b z ∧ b.page∈Shore.Q := by
  obtain ⟨i,t,s⟩ := forced b z d S eq (fun i u => (onCodes i u).trans (b.forced audit i)) quiet
  have g : Coast.Good Shore.body Shore.width b.page z := by
    by_contra no
    have missed := (audit b.page b.valid z).mp no
    exact missed.2 ((onZ.symm.trans s).symm ▸ pass i t : demand b.page z (defend R b.page z))
  exact ⟨⟨b.valid,price,g⟩,(Shore.original _).mpr ⟨b.valid,z,price,g⟩⟩

theorem simultaneous (g : full b z) (T : Finset W)
    (typed : ∀ y∈T, y.length=Shore.width b.page) :
    ∀ S⊆T, agrees b.page z (Finset.toList S) := by
  intro S sub
  exact ⟨g.2.1,fun y h => g.2.2 y (typed _ (sub (Finset.mem_toList.mp h)))⟩

theorem strict_global (audit : Crossing.contest R) (d : Dialogue Bool r h)
    (S : Finset (Slot E))
    (onCodes : ∀ i∈S, d.call (b.codes i).encode=defend R b.page (b.codes i).encode)
    (onZ : d.call z=defend R b.page z)
    (price : z.length≤b.page.length^3) (quiet : shadow b z S) (pass : accepts b S z)
    (invalid : ¬full b z) : S.card<2^h*(r+1) := by
  refine lt_of_le_of_ne (capacity b d S (fun i u => (onCodes i u).trans (b.forced audit i))) ?_
  intro eq
  exact invalid (certificate b audit d S eq onCodes onZ price quiet pass).1

theorem strict_core (audit : Crossing.contest R) (d : Dialogue Bool r h)
    {T : Finset W} (g : FinalWeave.Cube.Core b.page T) (D : Finset W)
    (onCodes : ∀ i∈FinalWeave.Cube.live b D,
      d.call (b.codes i).encode=defend R b.page (b.codes i).encode)
    (onZ : d.call z=defend R b.page z)
    (price : z.length≤b.page.length^3) (quiet : shadow b z (FinalWeave.Cube.live b D))
    (pass : accepts b (FinalWeave.Cube.live b D) z) :
    2^E<D.card+2^h*(r+1) := by
  have no : ¬ full b z := fun p => g.whole ⟨z,simultaneous b p T g.typed T le_rfl⟩
  have drop := strict_global b audit d _ onCodes onZ price quiet pass no
  have := FinalWeave.Cube.count b D
  omega

theorem base_price : b.base.length≤b.page.length^3 := by
  let i : Slot E := ⟨0,Nat.two_pow_pos _⟩
  exact (b.single i).1.symm.trans_le (b.short i)

def clear := ∀ i, demand b.page b.base (b.row i)

theorem cannot_extend (pass : clear b) (no : b.page∉Shore.Q)
    (audit : Crossing.contest R) (d : Dialogue Bool r h) (eq : 2^E=2^h*(r+1))
    (ok : ∀ i, d.call (b.codes i).encode=b.row i) :
    ∃ i, d.call b.base=b.row i ∧ demand b.page b.base (d.call b.base) ∧
      ¬ demand b.page b.base (defend R b.page b.base) ∧
      d.call b.base≠defend R b.page b.base := by
  obtain ⟨i,e⟩ := base b d eq ok
  have yes : demand b.page b.base (d.call b.base) := e.symm ▸ pass i
  have bad : ¬ Coast.Good Shore.body Shore.width b.page b.base := fun g =>
    no ((Shore.original _).mpr ⟨b.valid,_,base_price b,g⟩)
  have f := ((audit _ b.valid _).mp bad).2
  exact ⟨i,e,yes,f,fun h => f (h ▸ yes : demand b.page b.base (defend R b.page b.base))⟩

end
end KnotRoundTrip.Next.Saturation
