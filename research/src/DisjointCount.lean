import DisjointClass
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! Count unordered edges, not both directions. The constant
fallback attains the bound on their number. It is not claimed
to minimize the largest distance at the same time. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

open Finset

def graph (n : ℕ) (R : Bits → Bits) : Type :=
  {z : Finset Bits // ∃ x y, large n R x y ∧ z={x,y}}
theorem many (e : 0<n) (p : restorer n R) : Nonempty (Pattern n ↪ graph n R) := by
  choose X Y h using original e p
  let f : Pattern n → graph n R := fun i => ⟨_,X i,Y i,(h i).1,rfl⟩
  refine ⟨⟨f,fun i j t => ?_⟩⟩
  have k : X i∈(f j).val := by rw [←t];exact mem_insert_self _ _
  change X i∈({X j,Y j} : Finset Bits) at k
  simp only [mem_insert,mem_singleton] at k
  rcases k with k|k
  · exact (h i).2.1.symm.trans ((congrArg (pattern n) k).trans (h j).2.1)
  exact (h i).2.1.symm.trans ((congrArg (pattern n) k).trans (h j).2.2)

def neighbor (n : ℕ) (x y : Bits) :=
  y.length=size (page n) ∧ Assignment.get y (B n)=false ∧
    ∀ i, i≠B n → Assignment.get x i=Assignment.get y i
theorem neighbors (k : Assignment.get x (B n)=true) (l : Assignment.get y (B n)=false)
    (v : y.length=size (page n)) (h : Chambers.near (Assignment.get x) (Assignment.get y)) :
    neighbor n x y := by
  obtain ⟨j,u⟩ := h
  have f : B n=j := Classical.byContradiction fun t =>
    Bool.false_ne_true (l.symm.trans ((u _ t).symm.trans k))
  exact ⟨v,l,f.symm ▸ u⟩

theorem at_most_one (p : neighbor n x y) (q : neighbor n x z) : y=z := by
  refine List.ext_getElem (p.1.trans q.1.symm) ?_
  intro i f g
  have v : Assignment.get y i=Assignment.get z i := by
    by_cases e : i=B n
    · subst i;exact p.2.1.trans q.2.1.symm
    exact (p.2.2 i e).symm.trans (q.2.2 i e)
  simpa only [Assignment.get,List.getElem?_eq_getElem f,List.getElem?_eq_getElem g,Option.getD_some]
    using v

theorem view (e : 0<n) (g : graph n (simple n)) :
    ∃ x y, Side n x ∧ neighbor n x y ∧ g.val={x,y} := by
  obtain ⟨x,y,⟨l,k,a,b,t,m,q,r⟩,eq⟩ := g.2
  have h := actual_near a b t
  rw [simple,simple,compare] at m
  rcases required e h (exact a) (exact b) m with ⟨u,v,w⟩|⟨u,v,w⟩
  · exact ⟨x,y,⟨l,a,q,u,w⟩,neighbors u v k h,eq⟩
  refine ⟨y,x,⟨k,b,r,u,w⟩,neighbors u v l ?_,by rw [eq,pair_comm]⟩
  obtain ⟨i,h⟩ := h
  exact ⟨i,fun _ e => (h _ e).symm⟩

theorem few (e : 0<n) : Nonempty (graph n (simple n) ↪ Pattern n) := by
  choose A P f using view e
  refine ⟨⟨fun g => history n (A g),fun i j h => ?_⟩⟩
  have x := identity e (f i).1 (f j).1 h
  have y : P i=P j := at_most_one (f i).2.1 (x.symm ▸ (f j).2.1)
  exact Subtype.ext (by rw [(f i).2.2,(f j).2.2,x,y])

theorem minimum (e : 0<n) :
    Fintype.card (Pattern n)=2^(3*n) ∧
    (∀ R, restorer n R → Nonempty (Pattern n ↪ graph n R)) ∧
    restorer n (simple n) ∧ Nonempty (graph n (simple n) ≃ Pattern n) := by
  obtain ⟨f⟩ := few e
  obtain ⟨g⟩ := many e (works e)
  exact ⟨by simp [Pattern],fun _ h => many e h,works e,Function.Embedding.antisymm f g⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
