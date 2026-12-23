import FenceEuler

/-! On equality the non-distinguished part is a join of one
edge and two isolated vertices per data bit. Compute the exact
alternating sum directly from the mathematical face sets. -/
namespace KnotRoundTrip.Next.Fence
open Flags (Graph)
open Chambers.Geo (Space cube)
open Complexity BarrierRoundTrip
open Stars (W)
open Finset
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {m i j k : ℕ} {u v : Data} {G : Graph}

def block (m : ℕ) : Finset Cell :=
  {∅,{4*m+1},{4*m+2},{4*m+1,4*m+2},{4*m+3},{4*m+4}}
variable {s a b : Cell}

theorem block_sum (m : ℕ) : sum (block m)= -2 := by
  let f := 4*m
  have a : f+1≠f+2 := by omega
  have b : f+1≠f+3 := by omega
  have c : f+1≠f+4 := by omega
  have d : f+2≠f+3 := by omega
  have e : f+2≠f+4 := by omega
  have g : f+3≠f+4 := by omega
  have no (p q r : ℕ) (l : p≠r) : ({p,q} : Cell)≠{r} := by
    intro h
    have w : p∈({r} : Cell) := h ▸ mem_insert_self _ _
    exact l (mem_singleton.mp w)
  have h : ({f+1} : Cell)≠{f+1,f+2} := by
    intro k
    have w : f+2∈({f+1} : Cell) := k.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact a (mem_singleton.mp w).symm
  have j : ({f+2} : Cell)≠{f+1,f+2} := (no _ _ _ a).symm
  change sum ({∅,{f+1},{f+2},{f+1,f+2},{f+3},{f+4}} : Finset Cell)=_
  have k : (∅ : Cell)≠{f+1,f+2} := (insert_ne_empty _ _).symm
  simp [sum,sign,a,b,c,d,e,g,h,j,k,no _ (f+2) _ b,no _ (f+2) _ c]

theorem zone (p : s∈block m) :
    (∀ i∈s, 4*m < i ∧ i≤4*m+4) ∧
    ∀ i∈s, ∀ j∈s, i≠j → tip i∧tip j := by
  simp only [block,mem_insert,mem_singleton] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [tip,slot] <;> omega

theorem zone_back (p : ∀ i∈s, 4*m < i ∧ i≤4*m+4)
    (q : ∀ i∈s, ∀ j∈s, i≠j → tip i∧tip j) : s∈block m := by
  have elem (i) (v : i∈s) (u : ¬tip i) : s={i} := by
    ext j;rw [mem_singleton]
    exact ⟨fun l => Classical.byContradiction (fun e => u (q _ v _ l (Ne.symm e)).1),fun a => a.symm ▸ v⟩
  by_cases c : 4*m+3∈s
  · rw [elem _ c (by unfold tip slot;omega)];simp [block]
  by_cases d : 4*m+4∈s
  · rw [elem _ d (by unfold tip slot;omega)];simp [block]
  have tiny (i) (t : i∈s) : i=4*m+1 ∨ i=4*m+2 := by
    have k := p _ t
    have a : i≠4*m+3 := fun e => c (e ▸ t)
    have b : i≠4*m+4 := fun e => d (e ▸ t)
    omega
  have e (j) : j∈s ↔ (j=4*m+1 ∧ 4*m+1∈s) ∨ (j=4*m+2 ∧ 4*m+2∈s) := by
    exact ⟨fun h => (tiny _ h).imp (fun t => ⟨t,t ▸ h⟩) (fun t => ⟨t,t ▸ h⟩),
      fun r => r.elim (fun a => a.1.symm ▸ a.2) (fun a => a.1.symm ▸ a.2)⟩
  by_cases a : 4*m+1∈s <;> by_cases b : 4*m+2∈s
  · have v : s={4*m+1,4*m+2} := by ext j;rw [e];simp [a,b]
    rw [v];simp [block]
  · have v : s={4*m+1} := by ext j;rw [e];simp [a,b]
    rw [v];simp [block]
  · have v : s={4*m+2} := by ext j;rw [e];simp [a,b]
    rw [v];simp [block]
  have v : s=∅ := by ext j;rw [e];simp [a,b]
  rw [v];simp [block]

end
end KnotRoundTrip.Next.Fence
