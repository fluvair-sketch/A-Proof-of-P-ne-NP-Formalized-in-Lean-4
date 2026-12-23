import SingleDistanceInput

/-! The last auxiliary index occurs in the actual shifted CNF.
This provides one upper bound for all of the bit comparisons. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

namespace Edit
variable {n k : ℕ}
open Overall.Expand (family guard start)

def occurs (φ : CNF) (i : ℕ) :=
  ∃ c∈φ, ∃ l∈c, Lit.var l=i
variable {φ ψ : CNF}
theorem right (h : occurs ψ i) : occurs (φ++ψ) i := by
  obtain ⟨c,t,g⟩ := h
  exact ⟨c,List.mem_append_right _ t,g⟩
theorem shift (h : occurs φ i) (k : ℕ) :
    occurs (φ.mapVar (·+k)) (i+k) := by
  obtain ⟨c,u,l,t,rfl⟩ := h
  exact ⟨c.mapVar (·+k),List.mem_map.mpr ⟨_,u,rfl⟩,l.mapVar (·+k),
    List.mem_map.mpr ⟨_,t,rfl⟩,rfl⟩
theorem ends (n i : ℕ) :
    occurs (CNF.to3Aux i (family (input n))).1 (i+2*n+1) := by
  induction n generalizing i with
  | zero =>
    change occurs (CNF.to3Aux i (guard last::[])).1 (i+1)
    rw [CNF.to3Aux,last,Overall.Expand.clause]
    let c := [Lit.negVar (i+1),(Lit.pos 0).mapVar (·+6),Overall.Expand.right]
    refine ⟨c,List.mem_append_left _ (by simp [c]),Lit.negVar (i+1),by simp [c],rfl⟩
  | succ n ih =>
    rw [step]
    change occurs (CNF.to3Aux i (guard copy :: family (input n))).1 _
    rw [CNF.to3Aux]
    have t : (guard copy).tseitinFreshCount=2 := rfl
    rw [t,show i+2*(n+1)+1=i+2+2*n+1 by omega]
    exact right (ih _)

def offset (n : ℕ) := beginAt n+4+Overall.N (page n)
theorem before (n : ℕ) : offset n+2*n≤size (page n) := by
  have e : occurs (Overall.Expand.core (Overall.Expand.challenge (page n))) (beginAt n+2*n+1) := by
    rw [(board n).2.2.2]
    exact ends _ _
  have g : occurs (piece (page n)) (beginAt n+2*n+1+4) := right (shift e 4)
  have w : occurs (formula (page n)) (beginAt n+2*n+1+4+Overall.N (page n)) :=
    right (shift g _)
  obtain ⟨c,p,t,h,v⟩ := w
  have d := ((Clause.var_le_maxVar h).trans
    (CNF.clause_maxVar_le_maxVar p)).trans (CNF.maxVar_le_encode_length _)
  rw [v] at d
  unfold offset size Chambers.width;omega

end Edit

end
end KnotRoundTrip.Next.Shore.Apex.Single
