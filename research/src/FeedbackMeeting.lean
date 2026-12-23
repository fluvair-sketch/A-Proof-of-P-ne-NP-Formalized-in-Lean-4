import FeedbackParallel
import FeedbackContact
import CrossingSignal

/-! All row positions and all requests in one and the same grid. R is the actual selector used to build the public current-history board. A accepts a prescribed list at the new common code. The initial and returned code must not be silently identified. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

open CoastlineQ.Own
open Crossing (Point Trial)
variable {F J I G D : W → W} {B K C t : ℕ} {M : TM j}

def simultaneousAt (A R : W → W) (p : W) :=
  ∀ L U, partition p L U →
    let g := insertAt A p L U
    let d := defend R p
    let f := response p g d
    Legal p (L++U) g d ∧
    (∃ q, state p (L++U) q) ∧
    (¬∃ q, state p (L++U) q ∧ horizontal d q=q ∧ vertical g q=q) ∧
    (∀ q, state p (L++U) q → vertical g (horizontal d q)≠horizontal d (vertical g q)) ∧
    (∃ u w, Route f u (opp u) w ∧ w.count true%2=1 ∧
      KnotRoundTrip.B2.lifts (parity w) 1 ∧ KnotRoundTrip.B2.lifts (parity w) 3) ∧
    (∀ rank : Fin (Shore.width p) → ℕ, ∃ u v, flags p g d u v ∧ rank v.1≤rank u.1) ∧
    ∀ u v, edge f u v → flags p g d u v ∧
      ∀ (k : ℕ) (T : TM k), reads T p g d v.1 →
        ∃ x y : Row p, toggle x y u.1 ∧ x u.1=u.2 ∧ f x v.1=v.2 ∧ f y v.1=(!v.2) ∧
          ∃! r, Contact T x y u.1 r

theorem collected (e : eligible p) (a : chooses A) (s : Crossing.contest R) :
    simultaneousAt A R p := by
  intro L U v
  have h := any_register e a s v
  obtain ⟨b,c,u,_,_,q⟩ := frame e a s v
  exact ⟨h,b,c,u,(odd_return h).1,q,fun x y d =>
    ⟨demonstrates h d,fun _ _ r => contact d r⟩⟩

theorem owner (pt : Point M F B K C p) (l : 1024≤p.length) : eligible p := by
  obtain ⟨w,v⟩ := pt.actual
  refine ⟨pt.vertical.2.1.1.1,pt.vertical.1,?_⟩
  have size : 1024≤(Shore.page M w.val).length :=
    l.trans_eq (congrArg List.length v).symm
  rw [←v]
  exact Shore.arbitrary w.property size

def meets (M : TM j) :=
  ∃ (A F J R I G D : W → W) (B K C N : ℕ),
    A∈FP ∧ chooses A ∧ F∈FP ∧ J∈FP ∧ R∈FP ∧ Crossing.contest R ∧
    Crossing.individual I ∧ Crossing.aggregate G ∧ Crossing.readerFor D ∧
    ∀ n≥N, ∃ t, Trial M F J R B K C n t ∧
      Crossing.stablePrice I G D M B n (J (Crossing.panelAt M n)) ∧
      ∀ p∈Cylinder.block M n, eligible p ∧ simultaneousAt A R p ∧
        Crossing.shiftAt I G D M p t

set_option maxHeartbeats 900000 in
theorem together (e : Complexity.P=Complexity.NP) (h : Crossing.all_scales M) : meets M := by
  obtain ⟨A,a,f⟩ := uniform e
  obtain ⟨F,J,R,I,G,D,B,K,C,N,b,c,r,_,s,u,t,y,_,_,go⟩ := h
  refine ⟨A,F,J,R,I,G,D,B,K,C,max 1024 N,a,f,b,c,r,s,u,t,y,fun n l => ?_⟩
  obtain ⟨i,w⟩ := max_le_iff.mp l
  obtain ⟨v,q,z,k⟩ := go n w
  refine ⟨v,q,z,fun p b => ?_⟩
  have l := q.2.2.2 p b
  have eligibleP := owner l.2.1 (i.trans_eq l.1.symm)
  exact ⟨eligibleP,collected eligibleP f s,k p b⟩

theorem same_hypothesis (e : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (M : TM j), fast M ∧ meets M := by
  obtain ⟨j,a,T,⟨U,g,h⟩,k,_⟩ := Crossing.same_assumption e
  exact ⟨_,_,⟨a,U,g,h⟩,together e k⟩

end Native

end
end KnotRoundTrip.Next.Feedback
