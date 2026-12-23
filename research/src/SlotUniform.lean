import SlotTest
import PublicResult

/-! The continuous obstruction at one address matches the original
K15 test, and the ability to choose a retraction matches uniform
class equality. The existence of retractions at individual addresses
is not this uniformity condition. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Reverse (slots firstSet lastSet selected)
open Register (Gate)
open Thread (Public Built best)
open Plain (sound)
open BarrierRoundTrip.Positive (exhaustive sent)
open Together (Interval)
variable {C G : W → W} {D : Gate} {R : Reader} {r : W → W → ℝ}

theorem selected_top (b : ∀ x, Built x (G x)) (s : ∀ x, sound x (G x) (D x))
    {x a : W} (p : best x a) : a∈firstSet D x :=
  Reverse.first_mem.mpr ((Reverse.yes01 _ _ _).mp ((Reverse.obligatory (b x) (s x)).mpr p).1)

theorem cost (c : ∀ x, Positive.compiled x (C x))
    (b : ∀ x, Built x (G x)) (s : ∀ x, sound x (G x) (D x)) (u : Public D) :
    feasible C D ↔ P=NP := by
  constructor
  · rintro ⟨R,r,m,k,t⟩
    let L : Language := {z | selected D (pairFst z) (pairSnd z) ∧
      ¬signal r (pairFst z) (pairSnd z)=true}
    have l : L∈P := FPPred.mem_P ((Reverse.public_selection u).and t.not)
    refine Boundary.deterministic.mp ⟨L,l,fun x => (Boundary.unique_repair _ _).mpr ?_⟩
    intro a
    simp only [L,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    constructor
    · rintro ⟨p,n⟩
      exact not_not.mp (mt (measured c m k (Reverse.first_mem.mpr p)).mpr n)
    intro z
    have f := selected_top b s z
    exact ⟨Reverse.first_mem.mp f,mt (measured c m k f).mp (not_not.mpr z)⟩
  intro eq
  obtain ⟨H,f,v⟩ := std_reader c D
  have e : coNP=P := (NP_eq_coNP_of_P_eq_NP eq).symm.trans eq.symm
  have p : Boundary.peak∈P := e ▸ Boundary.co_complete.1
  have k : FPPred (fun z => z∈Boundary.peak) := exists_decisionFn_of_mem_P p
  exact ⟨_,_,f,precise_read D H,k.not.of_iff (fun z => (v _ _).symm)⟩

theorem locating (c : ∀ x, Positive.compiled x (C x))
    (b : ∀ x, Built x (G x)) (s : ∀ x, sound x (G x) (D x)) :
    {z | blocked (slots D (pairFst z) (C (pairFst z)) true false)
      (slots D (pairFst z) (C (pairFst z)) true true) (pairSnd z)}=Boundary.peak :=
  Set.ext fun z => (same_address (c (pairFst z)) (b _) (s _) (pairSnd z)).1

theorem all (c : ∀ x, Positive.compiled x (C x))
    (b : ∀ x, Built x (G x)) (s : ∀ x, sound x (G x) (D x)) (u : Public D) :
    (∃ R, realizer C D R) ∧
    (∀ x, ∃! a, blocked (slots D x (C x) true false) (slots D x (C x) true true) a) ∧
    (∀ x a w, exhaustive x a w → ∀ n (T : Interval),
      let t := blocked (slots D x (C x) true false) (slots D x (C x) true true) a
      (t ↔ ¬Positive.markedLaw (sent a w) n T.alarm T.stopwatch) ∧
      (t ↔ Positive.parity (C x) a true=true)) ∧
    (feasible C D ↔ P=NP) ∧
    (¬feasible C D ↔ PNP.ArithmeticTransfer.SourceTransfer) := by
  obtain ⟨F,t,_⟩ := std_reader c D
  have h := cost c b s u
  refine ⟨⟨_,t⟩,fun x => ?_,fun x a w p => clocks (c x) (b x) (s x) p,
    h,(not_congr h).trans BarrierRoundTrip.Positive.Lap.r1_strength.symm⟩
  obtain ⟨a,p,l⟩ := Thread.max_unique x
  have k (y) := (same_address (c x) (b x) (s x) y).1
  exact ⟨a,(k _).mpr p,fun y v => l _ ((k _).mp v)⟩

end
end KnotRoundTrip.Next.SlotSpace
