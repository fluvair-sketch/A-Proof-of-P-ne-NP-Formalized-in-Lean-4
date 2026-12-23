import SinglePublic
import SingleSlice

/-! Raising one observed bit in the same fixed formula preserves
every other physical coordinate, including all auxiliary bits. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

def set (z : Bits) (b : Bool) (a : TotalAssignment) :=
  Function.update a (Overall.N z) b
theorem at_mode (z : Bits) (b : Bool) (a : TotalAssignment) :
    set z b a (Overall.N z)=b := Function.update_self _ _ _
theorem away {i : ℕ} (e : i≠Overall.N z) : set z b a i=a i :=
  Function.update_of_ne e _ _
theorem payload (z : Bits) (b : Bool) (a : TotalAssignment) :
    data z (set z b a)=data z a := by
  funext i
  exact away (by omega : i+1+Overall.N z≠Overall.N z)
theorem previous (h : Overall.legal z a) (b : Bool) :
    Overall.legal z (set z b a) :=
  Overall.transfer h (fun _ e => away e.ne)
theorem lift (h : CNF.evalTotal a (formula z)=true) :
    CNF.evalTotal (set z true a) (formula z)=true := by
  rw [reads] at h ⊢
  rw [at_mode,payload]
  refine ⟨previous h.1 true,?_⟩
  have u := h.2
  cases e : a (Overall.N z) <;> rw [e] at u
  · exact raise u _
  exact u

theorem top_width (z : Bits) : 9+Overall.N z<Chambers.width (formula z) := by
  let c : Clause := [.negVar 8,.negVar 9,.pos 3]
  have v : c∈piece z := List.mem_append_left _ (show c∈rules by simp [rules,c])
  have u : c.mapVar (·+Overall.N z)∈formula z :=
    List.mem_append_right _ (List.mem_map.mpr ⟨c,v,rfl⟩)
  have g : (Lit.negVar 9).mapVar (·+Overall.N z)∈c.mapVar (·+Overall.N z) :=
    List.mem_map.mpr ⟨_,show Lit.negVar 9∈c by simp [c],rfl⟩
  exact Nat.lt_succ_of_le (((Clause.var_le_maxVar g).trans (CNF.clause_maxVar_le_maxVar u)).trans
    (CNF.maxVar_le_encode_length _))

theorem letter (h : Chambers.vertex (formula z) a) : Chambers.vertex (formula z) (set z true a) := by
  refine ⟨fun i k => (away ?_).trans (h.1 i k),lift h.2⟩
  have := top_width z;omega

theorem dominates (z : Bits) (s : Bool) : rays z false s⊆rays z true s := by
  rintro p ⟨v,w,u,g,_,r⟩
  exact ⟨v,w,_,lift g,at_mode _ _ _,by rw [payload];exact r⟩

theorem only_loss (g : Overall.clean z) :
    ¬(∀ s, rays z true s⊆rays z false s) ↔ ¬Tandem.test z := by
  apply not_congr
  constructor
  · intro k
    have e := Set.Subset.antisymm (k true) (dominates z true)
    have u : ContractibleSpace ↥(rays z true true) := (fills g).mpr (.inl rfl)
    rw [e] at u
    simpa using (fills g).mp u
  intro v s p e
  obtain ⟨t,h,l⟩ := e
  refine ⟨t,h,?_⟩
  by_contra k
  exact ((precise g).mp ⟨l,k⟩).2.2.2.2.2.2 v

end
end KnotRoundTrip.Next.Shore.Apex.Single
