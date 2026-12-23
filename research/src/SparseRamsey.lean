import SparseSurvival
import OracleResult

/-! A positive answer to the P/NP converse in Question 3.10
of Creiner–Jackson, arXiv:2210.12289v1. The hypothesis in that
converse is ordinary P ≠ NP, not a theorem of this file.
The stronger fixed-language statement is unconditional. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT 
open BarrierRoundTrip.OracleCompile (Job Code)
open scoped Classical
noncomputable section
open OracleControl (det nondet plain)
open Spot.Ordered (obstruction)
open BarrierRoundTrip (sigma_one)
open BarrierRoundTrip.Relative (fast)

def robust (R : Language → Prop) :=
  ∀ S : Language, S.Infinite → ∃ H⊆S, H.Infinite ∧ ∀ A, small A H → R A

/-- Every infinite reservoir, with any finite stem fixed beforehand.
In particular this applies to all genuine Ellentuck neighborhoods
where the stem lies before every element of the reservoir. -/
def ramsey (R : Language → Prop) :=
  ∀ (F S : Language), F.Finite → S.Infinite →
    ∃ H⊆S, H.Infinite ∧ ∀ Y⊆H, Y.Infinite → R (F∪Y)
def hits (R : Language → Prop) :=
  ∀ S : Language, S.Infinite → ∃ H⊆S, H.Infinite ∧ R H
def sep (A : Language) := det (oracle A)≠nondet (oracle A)
def hard (L A : Language) := L∉det (oracle A)

theorem stem {R} (h : robust R) : ramsey R := by
  intro F S p q
  obtain ⟨H,t,u,r⟩ := h S q
  refine ⟨H,t,u,fun Y v _ => r _ (near_sub ?_ p)⟩
  intro z o
  rcases o with e|e
  · exact .inr e
  exact .inl (v e)

theorem weak {R} (h : ramsey R) : hits R := by
  intro S p
  obtain ⟨H,t,u,r⟩ := h ∅ S Set.finite_empty p
  exact ⟨H,t,u,by simpa using r H Set.Subset.rfl u⟩

theorem room : (Set.univ : Language).Infinite := by
  apply (infinite_iff _).mpr
  intro n
  exact ⟨List.replicate (n+1) false,Set.mem_univ _,by simp⟩

theorem fixed (L : Language) : robust (survives L) := by
  intro S h
  obtain ⟨H,q,p,t⟩ := preserve (fun _ => L) h
  exact ⟨H,q,p,fun A a => t A a 0⟩

theorem exactly (L : Language) :
    (L∉P ↔ robust (hard L)) ∧ (L∉P ↔ ramsey (hard L)) ∧
    (L∉P ↔ hits (hard L)) ∧ (L∉P ↔ ∃ A : Language, hard L A) := by
  have a : L∉P → robust (hard L) := by
    intro h S p
    obtain ⟨H,l,r,b⟩ := fixed L S p
    exact ⟨H,l,r,fun Y y => mt (b Y y).1.mp h⟩
  have b : hits (hard L) → ∃ A : Language, hard L A := by
    intro p
    obtain ⟨H,_,_,f⟩ := p _ room
    exact ⟨H,f⟩
  have c : (∃ A : Language, hard L A) → L∉P := by
    rintro ⟨T,h⟩ p
    exact h (ignore p _)
  exact ⟨⟨a,c ∘ b ∘ weak ∘ stem⟩,⟨stem ∘ a,c ∘ b ∘ weak⟩,
    ⟨weak ∘ stem ∘ a,c ∘ b⟩,⟨b ∘ weak ∘ stem ∘ a,c⟩⟩

theorem entire_hierarchy :
    robust (fun A => (∀ L∈PH, survives L A) ∧
      det (oracle A) ∩ NP=P) := by
  intro S h
  obtain ⟨D,n⟩ := BarrierRoundTrip.HierarchyList.list_ph
  obtain ⟨H,u,v,g⟩ := preserve D h
  refine ⟨H,u,v,fun A a => ?_⟩
  have p (L) (z : L∈PH) : survives L A := by
    obtain ⟨i,rfl⟩ := n L z
    exact g _ a i
  refine ⟨p,Set.Subset.antisymm ?_ (fun L z => ⟨ignore z _,P_subset_NP z⟩)⟩
  rintro L ⟨x,y⟩
  exact (p L (mem_PH_iff.mpr ⟨1,by rw [sigma_one];exact y⟩)).1.mp x

theorem from_problem {L : Language} (h : L∈NP) (q : L∉P) :
    robust (fun A => hard L A ∧ L∈nondet (oracle A) ∧ sep A) := by
  intro S p
  obtain ⟨H,l,m,t⟩ := (exactly L).1.mp q S p
  refine ⟨H,l,m,fun Y u => ?_⟩
  have no := t _ u
  have yes := plain (oracle Y) h
  exact ⟨no,yes,fun e => no (show L∈det (oracle Y) by rw [e];exact yes)⟩

theorem obstruction_strength :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ robust (hard obstruction)) ∧
    (P≠NP ↔ ramsey (hard obstruction)) ∧
    (P≠NP ↔ ∃ A : Language, hard obstruction A) := by
  have t := Spot.Ordered.complete_problem.2.2
  have q := BarrierRoundTrip.Positive.Lap.r1_strength.symm.trans t
  exact ⟨t.trans (exactly _).1,q.trans (exactly _).2.1,q.trans (exactly _).2.2.2⟩

theorem converse (h : P≠NP) : robust sep ∧ ramsey sep := by
  have p := Spot.Ordered.complete_problem
  have t := from_problem p.2.1.1 (mt p.2.1.2.P_eq_NP_of_mem_P h)
  have q : robust sep := by
    intro S g
    obtain ⟨H,u,v,z⟩ := t S g
    exact ⟨_,u,v,fun A a => (z A a).2.2⟩
  exact ⟨q,stem q⟩

end
end KnotRoundTrip.Next.Sparse
