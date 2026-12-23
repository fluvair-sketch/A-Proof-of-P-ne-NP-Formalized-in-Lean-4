import LatticeMatrix
import LatticeBundle
import FeedbackMeeting

/-! Arbitrarily many vertical comparisons on one common horizontal grid. The first column is fixed by the actual last surviving positive completion. Each later row is chosen on one representative, then certified across the whole remaining subcube, including its response to as yet unchosen circuits. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

variable {F J R : Word → Word} {I G D : Word → Word} {B K C : ℕ}

def many_at (M : TM j) (m k t : ℕ) (J R : Word → Word) :=
  ∃ (y : Word) (X : Face m) (A : ℕ → RawCircuit) (r : ℕ → Word),
    Front M m J t y (A 0) ∧ X.pins.card≤2*k ∧
    stage M X R k A r ∧ shared M X k A r ∧ uniformRest M X R A r k ∧
    ∀ i<k, (r i).length=Shore.width y ∧ Shore.rawTest y (A 0).encode (r i)=[true]

theorem many_columns (g : strong M m) (z : Crossing.Trial M F J R B K C (length M m) t)
    (v : Crossing.contest R) (l : k≤Coast.Native.limit (length M m)) :
    many_at M m k t J R := by
  obtain ⟨y,A,f⟩ := same_offer z
  obtain ⟨X,S,r,u,w,c,b,h⟩ := rectangle g v f.budget l
  rw [←u] at f
  refine ⟨y,X,S,r,f,w,c,b,h,fun i q => ?_⟩
  have e := (c i q).2.1
  have y' : (r i).length=Shore.width y := by
    rw [Crossing.dim f.works.1,f.size,e];unfold Coast.Native.trialBitLength;omega
  exact ⟨y',((Shore.applies ..).mp (f.works.2 _ y')).2⟩

def combined (M : TM j) :=
  ∃ (A F J R I G D : Word → Word) (B K C N : ℕ),
    A∈FP ∧ Feedback.Native.chooses A ∧ F∈FP ∧ J∈FP ∧ R∈FP ∧ Crossing.contest R ∧
    Crossing.individual I ∧ Crossing.aggregate G ∧ Crossing.readerFor D ∧
    ∀ m≥N, ∃ t,
      Crossing.Trial M F J R B K C (length M m) t ∧
      (∀ k≤Coast.Native.limit (length M m), many_at M m k t J R) ∧
      ∀ u : Digits m,
        Feedback.Native.simultaneousAt A R (packet M u) ∧
        Crossing.shiftAt I G D M (packet M u) t

set_option maxHeartbeats 800000 in
theorem combine (fast : CoastlineQ.Own.fast M) (w : Feedback.Native.meets M) : combined M := by
  obtain ⟨A,F,J,R,I,G,D,B,K,C,N,a,z,f,j,r,v,b,c,p,h⟩ := w
  obtain ⟨W,g⟩ := abundant fast
  refine ⟨A,F,J,R,I,G,D,B,K,C,max N W,a,z,f,j,r,v,b,c,p,fun m l => ?_⟩
  have wide := g m (max_le_iff.mp l).2
  obtain ⟨t,y,_,u⟩ := h (length M m) (by unfold length;omega)
  exact ⟨t,y,fun k w => many_columns wide y v w,fun x => (u _ (there M x)).2⟩
theorem joint (e : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (M : TM j), fast M ∧ combined M := by
  obtain ⟨j,M,h,u⟩ := Feedback.Native.same_hypothesis e
  exact ⟨j,M,h,combine h u⟩

end Cube

end
end KnotRoundTrip.Next.OwnerRows
