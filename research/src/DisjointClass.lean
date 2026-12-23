import DisjointCheap
import DisjointPacket

/-! Count high endpoints of large edges for the fallback rule
after all unmentioned positions have been fixed. A positive X0
leaves only the last wire of the negative-first clause in each pair. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

structure Side (n : ℕ) (x : Bits) : Prop where
  width : x.length=size (page n)
  valid : target (page n) true x
  fixed : ordinary n x
  high : Assignment.get x (B n)=true
  value : Sensitivity.value n (Assignment.get x)=true

def history (n : ℕ) (x : Bits) : Pattern n :=
  fun i => Assignment.get x (G n (2*i.val+1))
theorem at_input (e : 0<n) (h : Side n x) :
    (∀ i≤2*n, Assignment.get x (X n i)=true) ∧
    ∀ j<6*n, Assignment.get x (F n j)=need true j ∧
       (need true j=false → Assignment.get x (G n j)=false) := by
  have v := returnable (exact h.valid) h.high
  have p := pinned (left v)
  have k := reason p (left v)
  have d (i) : X n i≠N n := by rw [xloc];omega
  have m : value n (set (page n) false (Assignment.get x))=true := (away (d 0)).trans h.value
  refine ⟨fun i b => (away (d i)).symm.trans ((p i b).trans m),fun j l => ?_⟩
  have a : F n j≠N n := by rw [floc];omega
  have b : G n j≠N n := by rw [gloc];omega
  have t := k j l
  rw [m,away a,away b] at t
  exact ⟨t.1,fun k => t.2 (t.1.trans k)⟩

theorem wires_same (e : 0<n) (a : Side n x) (b : Side n y) (q : history n x=history n y)
    (l : j<6*n) : Assignment.get x (G n j)=Assignment.get y (G n j) := by
  rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
  · have w : need true j=false := by simp [need,direction,h]
    exact ((at_input e a).2 j l).2 w |>.trans (((at_input e b).2 j l).2 w).symm
  have u : j=2*(j/2)+1 := by omega
  have r := congrFun q ⟨j/2,by omega⟩
  rw [u]
  exact r
theorem identity (e : 0<n) (a : Side n x) (b : Side n y)
    (q : history n x=history n y) :
    x=y := by
  have pos (i : ℕ) (l : i<size (page n)) : Assignment.get x i=Assignment.get y i := by
    by_cases k : i=B n
    · subst i;exact a.high.trans b.high.symm
    by_cases t : X n 0 ≤ i ∧ i≤X n (2*n)
    · rw [xloc,xloc] at t
      let j := i-(10+N n)
      have v : j≤2*n := by unfold j;omega
      have r : i=X n j := by rw [xloc];unfold j;omega
      rw [r];exact ((at_input e a).1 j v).trans ((at_input e b).1 j v).symm
    by_cases f : F n 0 ≤ i ∧ i<F n 0+12*n
    · let j := (i-F n 0)/2
      have v : j<6*n := by unfold j;omega
      have h : i=F n j ∨ i=G n j := by
        rw [floc,gloc];unfold j;rw [floc] at f ⊢;omega
      rcases h with h|h
      · rw [h];exact ((at_input e a).2 j v).1.trans ((at_input e b).2 j v).1.symm
      rw [h];exact wires_same e a b q v
    exact (a.fixed _ l ⟨k,t,f⟩).trans (b.fixed _ l ⟨k,t,f⟩).symm
  refine List.ext_getElem (a.width.trans b.width.symm) ?_
  intro i u v
  simpa only [Assignment.get,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,Option.getD_some]
    using pos i (u.trans_eq a.width)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
