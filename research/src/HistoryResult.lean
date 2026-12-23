import HistoryBraid
import ExpoPadding
import Complexitylib.Classes.Containments.PHSubsetPSPACE
import Complexitylib.Classes.Containments.PSPACESubsetEXP

/-! Ordinary-machine comparison on the current input. Even the
stronger two-coordinate invariant under this explicit rule is
entirely determined by the verdict. The hard control is outside P.
The monitor is NP-complete and no lower bound beyond that is assumed. -/
namespace KnotRoundTrip.Next.History
open Complexity
open scoped Classical
noncomputable section
open Spot.Ordered (obstruction)
open Coherence.High (strand clear active)
open Spot.Ordered.Screen (slide)
open B2 (Diagram)

def monitored (z : W) := z∈obstruction
theorem NP_bound : NP⊆EXP := by
  intro L h
  exact PSPACE_subset_EXP (PH_subset_PSPACE
    (mem_PH_iff.mpr ⟨1,by rw [BarrierRoundTrip.sigma_one];exact h⟩))

def projectedWord {r : ℕ} (M : TM r) (T : ℕ → ℕ) :=
  ∃ f∈FP, represents projected M T f
def fullWord {r : ℕ} (M : TM r) (T : ℕ → ℕ) :=
  represents unrestricted M T (fun _ => [])

theorem monitor :
    ∃ r d, ∃ M : TM r, ∃ T : ℕ → ℕ, BigO T (fun n => 2^n^(d:ℕ)) ∧
      M.DecidesInTime obstruction T ∧ fullWord M T ∧
      (projectedWord M T ↔ P=NP) ∧
      (¬projectedWord M T ↔ PNP.ArithmeticTransfer.SourceTransfer) ∧
      ∀ z u, presents M T z u →
        (B2.links (B2.exp (u++u)) 1 ↔ ¬Spot.Ordered.shrinks false z) ∧
        projected z (u++inverse u) [] := by
  have h := Spot.Ordered.complete_problem
  obtain ⟨d,r,M,T,p,g⟩ := Set.mem_iUnion.mp (NP_bound h.2.1.1)
  have j : projectedWord M T ↔ P=NP :=
    (accessible M T p).trans ⟨h.2.1.2.P_eq_NP_of_mem_P,fun e => e.symm ▸ h.2.1.1⟩
  exact ⟨r,d,M,T,g,p,(free _ _ p).2,j,
    (not_congr (accessible M T p)).trans h.2.2.symm,
    fun z u v => ⟨(behavior _ _ p v).2.2.2.2,(behavior _ _ p v).2.1⟩⟩

theorem exponential_control :
    Expo.evaluator.DecidesInTime Expo.hard Expo.duration ∧ Expo.hard∈EXP ∧
    ¬kept Expo.evaluator Expo.duration ∧ ¬projectedWord Expo.evaluator Expo.duration ∧
    fullWord Expo.evaluator Expo.duration ∧
    ∀ x u, presents Expo.evaluator Expo.duration x u →
      (B2.links (B2.exp (u++u)) 1 ↔ x∈Expo.hard) ∧ projected x (u++inverse u) [] :=
  ⟨Expo.correct,Expo.exponential,mt (necessary _ Expo.correct) Expo.slow,
    mt (accessible _ _ Expo.correct).mp Expo.slow,(free _ _ Expo.correct).2,
    fun _ _ p => ⟨(behavior _ _ Expo.correct p).2.2.2.2,(behavior _ _ Expo.correct p).2.1⟩⟩

/-- No new host panel in this theorem. Use the actual full public z
for a standard P language, and occupy the same two high seats on z
that were examined in the K15 and slot comparisons. -/
def sameBoard (w : W) (u : Diagram) :=
  let p := strand w false (u++u)
  let q := strand w false (u++inverse u)
  let e := strand w false []
  B2.links (B2.exp (u++u)) 1 ∧ B2.links (B2.exp (u++inverse u)) 0 ∧
    ¬slide (clear w) p e ∧ slide (active w) p e ∧ slide (clear w) q e ∧
    (∀ t, active w (p t) ∧ active w (q t))

theorem actual {w : W} {u : Diagram} (l : 8≤w.length) (a : B2.exp u=1) :
    sameBoard w u := by
  have h : B2.exp (u++u)=2 := by rw [B2.stack,a];rfl
  have b : B2.exp (u++inverse u)=0 := by rw [B2.stack,opposite,add_neg_cancel]
  exact ⟨h,b,mt (Coherence.High.screen l).mp (by rw [h,B2.exp];decide),
    (Coherence.High.whole l).mpr (by rw [h,B2.exp];decide),
    (Coherence.High.screen l).mpr b,fun _ => ⟨(Coherence.High.valid l _ _ _).1,
      (Coherence.High.valid l _ _ _).1⟩⟩

theorem polynomial_control :
    ∃ r d, ∃ M : TM r, ∃ T : ℕ → ℕ, BigO T (·^(d:ℕ)) ∧
      M.DecidesInTime Elevator.Middle.language T ∧
      ∃ f∈FP, (∀ x, presents M T x (f x)) ∧
      ∀ w : W, 8≤w.length →
        let z := Spot.Free.board w
        sameBoard w (f z) ∧
        Spot.Ordered.bad z 0 ∧ ¬Spot.Ordered.shrinks false z ∧ Spot.Ordered.shrinks true z := by
  obtain ⟨d,r,M,T,h,q⟩ := Set.mem_iUnion.mp Elevator.Middle.in_P
  obtain ⟨f,p,v⟩ := machine_word M h q
  refine ⟨r,d,M,T,q,h,f,p,v,fun w l => ?_⟩
  have a := Spot.Free.yes w
  have y : Spot.Free.board w∈Elevator.Middle.language := (NameSwap.yes _).mpr ⟨_,a.2.2⟩
  have k := (agrees M h (v (Spot.Free.board w))).2
  rw [ite_eq_left y] at k
  exact ⟨actual l k,(Spot.Ordered.classify _ _).mpr ⟨rfl,a⟩,(Spot.Ordered.two_returns w).2⟩

end
end KnotRoundTrip.Next.History
