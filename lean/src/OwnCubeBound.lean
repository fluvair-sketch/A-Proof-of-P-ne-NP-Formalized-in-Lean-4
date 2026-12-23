import OwnBareNegative
import FWBalance

/-! Charge the extra central input. A decision tree correct on
the selected codes at the old equality must return one of their
rows on the common center. This assertion uses the actual center
path, not an assumption that the center is in the selected board. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.CircuitCode
open PNP.Replay
open KnotRoundTrip.Next
open Feedback.Native
open Port
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {E r h : ℕ} (b : Board E)

def Fits (S : Finset (Slot E)) (p : Dialogue Bool r h) :=
  ∀ i∈S, p.call (b.codes i).encode=b.row i

theorem room (S : Finset (Slot E)) (p : Dialogue Bool r h) (ok : Fits b S p) :
    S.card≤2^h*(r+1) := by
  simpa only [Fintype.card_bool] using Dialogue.capacity b (by simp) p S ok

theorem augmented (S : Finset (Slot E)) (p : Dialogue Bool r h)
    (ok : Fits b S p) (other : ∀ i∈S, p.call b.base≠b.row i) :
    S.card+1≤2^h*(r+1) := by
  induction p generalizing S with
  | @stop r h ans =>
    have none : S=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i l
      exact other i l (ok i l)
    rw [none,Finset.card_empty]
    change 0<_
    positivity
  | @read r h k next ih =>
    let U := S.filter (fun i => b.site i≠k)
    have work : Fits b U (next b.base[k]?) := by
      intro i v
      obtain ⟨l,ne⟩ := Finset.mem_filter.mp v
      have m := ok i l
      rw [Dialogue.call,Dialogue.run,(b.single i).2.2.2 k (Ne.symm ne)] at m
      exact m
    have prior := ih b.base[k]? U work (fun i l => other i (Finset.mem_filter.mp l).1)
    have rest : (S.filter (fun i => ¬ b.site i≠k)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact b.sites ((not_not.mp (Finset.mem_filter.mp hi).2).trans
        (not_not.mp (Finset.mem_filter.mp hj).2).symm)
    have total := Finset.card_filter_add_card_filter_not (s:=S) (p:=fun i => b.site i≠k)
    have q := Nat.two_pow_pos h
    rw [Nat.mul_succ]
    unfold U at prior
    omega
  | @ask r h f next ih =>
    have branch (a : Bool) : Fits b (b.arm S f a) (next a) := by
      intro i l
      obtain ⟨m,eq⟩ := Finset.mem_filter.mp l
      rw [←eq]
      exact ok i m
    have extra := ih (f b.base) _ (branch (f b.base))
      (fun i l => other i (Finset.mem_filter.mp l).1)
    have sum := b.arms S f
    have spare := room b _ _ (branch (!(f b.base)))
    rw [pow_succ',Nat.mul_assoc]
    cases eq : f b.base <;> rw [eq] at extra spare <;> simp only [Bool.not_true,Bool.not_false] at spare <;> omega

theorem hits (S : Finset (Slot E)) (p : Dialogue Bool r h)
    (ok : Fits b S p) (tight : 2^h*(r+1)≤S.card) :
    ∃ i∈S, p.call b.base=b.row i := by
  by_contra! fail
  have bound := augmented b S p ok fail
  omega

theorem pressure (S : Finset W) (p : Dialogue Bool r h)
    (ok : Fits b (live b S) p) (other : ∀ i∈live b S, p.call b.base≠b.row i) :
    2^E<S.card+2^h*(r+1) := by
  have earlier := FinalWeave.Cube.count b S
  have extra := augmented b (live b S) p ok other
  omega

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.augmented
#print axioms CoastlineQ.Own.Cube.hits
#print axioms CoastlineQ.Own.Cube.pressure
