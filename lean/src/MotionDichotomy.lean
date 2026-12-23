import MotionBoard

/-! The semantic transition on actual runs, including every input
of the P problem, can be DP-complete even when the computation is
a reliable uniform polynomial-time decision of that P problem.
There is no claim that the decision task includes the auxiliary label. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

open Motion (cutAt compatible)
open Cache (machine clock)
def observedChange (M : TM k) : Language := {z | z∈Row.legal ∧ 6≤N z ∧
    ∃ t, cutAt M z (stop z) t ∧ broke M Row.legal z t}

theorem always (M : TM k) (h : i<x.length) : cutAt (machine M) x i (i+1) := by
  have v := Motion.reached (machine M) x _ (Cache.upto M _ h)
  refine ⟨⟨?_,fun j p => ?_⟩,v⟩
  · have r := Motion.during (machine M) v (Nat.le_succ (i+1))
    exact (Cache.head M r).trans (min_eq_left (by omega))
  have r := Motion.during (machine M) v (show j ≤ i+1+1 by omega)
  exact ((Cache.head M r).trans_le (min_le_left _ _)).trans (Nat.le_of_lt_succ p)

theorem realized (M : TM k) : observedChange (machine M)=decision M := by
  ext z
  constructor
  · rintro ⟨s,l,t,c,p⟩
    have b := (diagonal _ ((canonical_iff z).mpr ⟨s,l⟩) c).mp p
    rwa [identical (machine M) M] at b
  intro h
  have a := (canonical_iff _).mpr ⟨h.1,h.2.1⟩
  have c := always M (spatial a).1
  exact ⟨h.1,h.2.1,_,c,(diagonal _ a c).mpr ((identical M (machine M)) ▸ h)⟩

theorem any (L : Language) (p : L∈P) :
    ∃ r d, ∃ A : TM (r+1), ∃ T, A.DecidesInTime L T ∧ BigO T (·^d) ∧ Cache.physical A ∧
      DPComplete (observedChange A) ∧
      ∀ z, canonical z → cutAt A z (stop z) (stop z+1) ∧
        (broke A Row.legal z (stop z+1) ↔ z∈observedChange A) := by
  obtain ⟨_,n,M,T,r,q⟩ := Set.mem_iUnion.mp p
  obtain ⟨d,t⟩ := Cache.poly q
  refine ⟨n,d,machine M,clock T,Cache.decides _ r,t,Cache.schedule _,?_,fun z h => ?_⟩
  · rw [realized];exact complete M
  have b := always M (spatial h).1
  rw [realized,←identical (machine M) M]
  exact ⟨b,diagonal _ h b⟩

theorem middle :
    ∃ r d, ∃ A : TM (r+1), ∃ T, A.DecidesInTime Elevator.Middle.language T ∧
      BigO T (·^d) ∧ Cache.physical A ∧ DPComplete (observedChange A) ∧
      ∀ x, (compress x∈Elevator.Middle.language ↔ x∈ThreeSAT.language) ∧
      (6≤count x → cutAt A (compress x) (stop (compress x)) (stop (compress x)+1) ∧
        (broke A Row.legal (compress x) (stop (compress x)+1) ↔ compress x∈observedChange A)) := by
  obtain ⟨r,d,M,T,p,u,h,a,f⟩ := any _ Elevator.Middle.in_P
  exact ⟨r,d,M,T,p,u,h,a,fun x => ⟨verdict _,fun l =>
    f _ ((canonical_iff _).mpr ⟨⟨x,rfl⟩,by rw [scale];exact l⟩)⟩⟩
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
