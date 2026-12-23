import ApexBody

/-! The two discarded coordinates collapse toward the tag vertex.
The homotopy stays in the link. For the complete side the entire
link also contracts there. -/
namespace KnotRoundTrip.Next.Shore.Apex
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {m s t h x y l : Bool} {a : TotalAssignment}

open unitInterval
open scoped ContinuousMap

variable {p : Point}
def drop (a : ℝ) (p : Point) : Point :=
  (p.1+a*(p.2.2.1+p.2.2.2.1),p.2.1,(1-a)*p.2.2.1,(1-a)*p.2.2.2.1,p.2.2.2.2)
theorem within (h : p∈link m s) (a : I) : drop a.val p∈link m s := by
  rcases p with ⟨t,g,x,y,l⟩
  obtain ⟨⟨r,b,c,d,e⟩,v,q⟩ := h
  rw [literal] at q
  have n := sub_nonneg.mpr a.2.2
  refine ⟨⟨add_nonneg r (mul_nonneg a.2.1 (add_nonneg c d)),b,
    mul_nonneg n c,mul_nonneg n d,e⟩,?_,?_⟩
  · simp only [drop,mass] at v ⊢;linarith
  rw [drop,literal];dsimp only
  intro k
  obtain ⟨h,z,j⟩ := q k
  simp only [h,z,add_zero,mul_zero]
  exact ⟨True.intro,True.intro,j⟩

theorem starts (p : Point) : drop 0 p=p := by simp [drop]
theorem stationary (a : ℝ) (t h l : ℝ) : drop a (t,h,0,0,l)=(t,h,0,0,l) := by simp [drop]

def apex : Point := (1,0,0,0,0)
theorem point (m s : Bool) : apex∈link m s := by
  refine ⟨by simp [apex,positive],by simp [apex,mass],?_⟩
  exact (literal _ _ _ _ _ _ _).mpr (by simp [wall])
def shift (a : ℝ) (p : Point) : Point :=
  (a+(1-a)*p.1,(1-a)*p.2.1,(1-a)*p.2.2.1,(1-a)*p.2.2.2.1,(1-a)*p.2.2.2.2)
theorem stays (k : ¬(m=true ∧ s=true)) (h : p∈link m s) (a : I) :
    shift a.val p∈link m s := by
  rcases p with ⟨t,g,x,y,l⟩
  obtain ⟨⟨r,b,c,d,e⟩,v,q⟩ := h
  rw [literal] at q
  have n := sub_nonneg.mpr a.2.2
  refine ⟨⟨add_nonneg a.2.1 (mul_nonneg n r),mul_nonneg n b,
    mul_nonneg n c,mul_nonneg n d,mul_nonneg n e⟩,?_,?_⟩
  · simp only [shift,mass] at v ⊢
    have w := congrArg (a.val * ·) v
    nlinarith
  rw [shift,literal];dsimp only
  intro z
  obtain ⟨a₁,a₂,_⟩ := q (fun f => z (by rw [f,mul_zero]))
  exact ⟨by rw [a₁,mul_zero],by rw [a₂,mul_zero],fun u v => (k ⟨u,v⟩).elim⟩

theorem full (k : ¬(m=true ∧ s=true)) : ContractibleSpace ↥(link m s) := by
  apply Seam.contracts (a:=⟨apex,point m s⟩)
  exact ⟨fun u => shift u.1.val u.2.val,by unfold shift;fun_prop,
    fun u => stays k u.2.2 u.1,fun _ => by simp [shift],fun _ => by simp [shift,apex]⟩

end
end KnotRoundTrip.Next.Shore.Apex
