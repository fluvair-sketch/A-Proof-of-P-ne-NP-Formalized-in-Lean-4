import MemoryQuotient
import Nesting

/-! # Exposing any relative bit through the same old readout

The monitor reads only the original relative comparison (i,j). If it
must be correct for every next gate, its state distinguishes every orbit
under simultaneous complement. This is a statement about an online
interface without old transcripts or free access to private witnesses.
-/
namespace Continuations
open Calibrate MemoryQuotient
variable {I : Type} [DecidableEq I]

def equivalent (i j : I) (p q : Calibrate.Vector I) := ∀ w : List (Gate I),
  Calibrate.read (play p w) i j = Calibrate.read (play q w) i j

theorem sample (p : Calibrate.Vector I) (g : Gate I) :
    Calibrate.read (step p g) g.dst g.left = !(Calibrate.read p g.dst g.right) := by
  have d : step p g g.dst = (p g.dst ^^ select p g) := ite_eq_left rfl
  have l : step p g g.left = p g.left := ite_eq_right g.dl.symm
  unfold Calibrate.read
  rw [d,l]
  exact (by decide : ∀ a b c : Bool, ((a ^^ !(b ^^ c)) ^^ b) = !(a ^^ c)) _ _ _

theorem one_suffices {i j : I} (ij : i ≠ j) {p q : Calibrate.Vector I}
    (same : Calibrate.read p i j = Calibrate.read q i j)
    (more : ∀ g : Gate I, g.dst=i → g.left=j →
      Calibrate.read (step p g) i j = Calibrate.read (step q g) i j) :
    rel p i = rel q i := by
  funext k
  by_cases ik : i=k
  · subst k;simp [rel,Calibrate.read]
  by_cases jk : j=k
  · subst k;exact same
  let g : Gate I := ⟨i,j,k,ij,ik,jk⟩
  have e := more g rfl rfl
  change Calibrate.read (step p g) g.dst g.left = Calibrate.read (step q g) g.dst g.left at e
  rw [sample,sample] at e
  exact (by decide : ∀ a b : Bool, (!a) = (!b) → a=b) _ _ e

theorem criterion {i j : I} (ij : i ≠ j) (p q : Calibrate.Vector I) :
    equivalent i j p q ↔ rel p i = rel q i := by
  constructor
  · intro h
    exact one_suffices ij (h []) (fun g _ _ => h [g])
  · intro same w
    have e : rel (play p w) i = rel (play q w) i := by rw [← track,← track,same]
    exact congrFun e j

theorem exactly {i j : I} (ij : i ≠ j) (p q : Calibrate.Vector I) :
    equivalent i j p q ↔ q=p ∨ q=complement p :=
  (criterion ij _ _).trans (relative_iff i _ _)

/-- No fixed representative is ever required: one coordinate bit is redundant. -/
def anchored {n : ℕ} (w : Fin n → Bool) : Calibrate.Vector (Fin (n+1)) := Fin.cons false w

theorem separated {n : ℕ} {j : Fin (n+1)} (hj : 0 ≠ j) (x y : Fin n → Bool)
    (e : equivalent 0 j (anchored x) (anchored y)) : x=y := by
  rcases (exactly hj _ _).mp e with same|different
  · funext k
    simpa [anchored] using (congrFun same k.succ).symm
  · have contra := congrFun different 0
    simp [anchored,complement] at contra

/-- Even a completely arbitrary encoding of the memory needs 2^n states
for the 2^n relative representatives. The upper bound is `track`. -/
theorem lower {n : ℕ} {j : Fin (n+1)} (hj : 0 ≠ j) {M : Type} [Fintype M]
    (encode : (Fin n → Bool) → M)
    (ok : ∀ x y, encode x = encode y → equivalent 0 j (anchored x) (anchored y)) :
    2^n ≤ Fintype.card M := by
  have inj : Function.Injective encode := fun x y h => separated hj x y (ok x y h)
  simpa using Fintype.card_le_of_injective _ inj
end Continuations
