import OwnContext
import OwnWindowDepth
import Ordered

/-! A linear-depth context and exponentially many actual donors.
The set of retained readings may be chosen by the backwards route.
Every atom which it tests is an originally encoded two-slot fact. -/
namespace CoastlineQ.Own.Witnesses
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant AllBack Backward Contest
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (T : ℕ → ℕ) (c : ℕ)

def group (n : ℕ) (x : Qualified A) (D : Finset ℕ) :=
  restrict A x (cohort A T n) D

def frontier (n : ℕ) (x : Qualified A) :=
  ∃ (D : Finset ℕ) (V : Finset Bits),
    D.card≤n/4 ∧ 2^(n/4)≤V.card ∧
    (∀ y∈V, y.length=spare A T n ∧
      ∃ z : Qualified A, (family A).packet z=inputAt A T n y ∧ group A T n x D z) ∧
    Route A x (group A T n x D) (jointly (packet A x) (reach c n))
      (elapsed A T n-5) (n/4) (high (verdictAddr j)) ⟨Park.header A,ink⟩ ∧
    StopReason A x (group A T n x D) (jointly (packet A x) (reach c n))
      (elapsed A T n-5) (n/4)

theorem quarter (fixed : Fixed j A T c) :
    ∃ N, ∀ n≥N, n/2≤spare A T n ∧
    ∀ y : Bits, y.length=spare A T n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T n y ∧ length A x=n ∧
      Lock A x (elapsed A T n-5) (Contest.allowance c n) ∧ frontier A T c n x := by
  obtain ⟨N,h⟩ := retained fixed
  refine ⟨N,fun n l => ?_⟩
  obtain ⟨free,wide,g⟩ := h n l
  refine ⟨free,fun y m => ?_⟩
  obtain ⟨x,w,size,hold,p⟩ := g y m
  obtain ⟨D,V,u,b,v,r⟩ := p (n/4) (by omega)
  have high : 2^(n/4)≤V.card :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : n/4≤spare A T n-n/4)).trans b
  exact ⟨x,w,size,hold,D,V,u,high,v,r,r.outcome⟩

theorem theorem_of_collapse (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (c : ℕ), Fixed j A T c ∧
    ∃ N, ∀ n≥N, n/2≤spare A T n ∧
      ∀ y : Bits, y.length=spare A T n →
      ∃ x : Qualified A, (family A).packet x=inputAt A T n y ∧ length A x=n ∧
        Lock A x (elapsed A T n-5) (Contest.allowance c n) ∧ frontier A T c n x := by
  obtain ⟨k,M,t,b,h⟩ := Contest.exponential eq
  exact ⟨k,M,t,b,h,quarter M t b h⟩

end
end CoastlineQ.Own.Witnesses
#print axioms CoastlineQ.Own.Witnesses.quarter
#print axioms CoastlineQ.Own.Witnesses.theorem_of_collapse
