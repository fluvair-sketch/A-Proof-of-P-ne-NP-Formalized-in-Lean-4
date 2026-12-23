import TripletShare

/-! The shared variable is at 31j, followed by fifteen adjacent
even/odd pairs. The physical indexing is bijective on the tail. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}

def index : Slot → ℕ
  | .inl i => 31*i
  | .inr (b,(j,k),r) => 31*j+1+10*k.val+2*r.val+b.toNat
def loc (z : Bits) (p : Slot) := Overall.N z+index p
theorem later (z : Bits) (p : Slot) : Overall.N z≤loc z p := Nat.le_add_right _ _

theorem unique (z : Bits) : Function.Injective (loc z) := by
  rintro (i|⟨b,⟨j,k⟩,r⟩) (w|⟨d,⟨s,t⟩,v⟩) h
  · exact congrArg Sum.inl (by simp [loc,index] at h;omega)
  · cases d <;> simp [loc,index] at h <;> omega
  · cases b <;> simp [loc,index] at h <;> omega
  have hb : b.toNat≤1 := by cases b <;> decide
  have hd : d.toNat≤1 := by cases d <;> decide
  simp only [loc,index,Nat.add_right_inj] at h
  have e : j=s := by
    by_contra neq
    rcases lt_or_gt_of_ne neq with t|t <;> omega
  subst s
  have f : k=t := by
    apply Fin.ext
    by_contra neq
    rcases lt_or_gt_of_ne neq with w|w <;> omega
  subst t
  have u : r=v := by apply Fin.ext;omega
  subst v
  have x : b=d := by cases b <;> cases d <;> simp at h ⊢ <;> omega
  subst d;rfl

theorem covers_index (h : Overall.N z ≤ i) : ∃ p, loc z p=i := by
  let j := (i-Overall.N z)/31
  let t := (i-Overall.N z)%31
  have q : t + 31*j = i-Overall.N z := Nat.mod_add_div _ _
  have small : t<31 := Nat.mod_lt _ (by decide)
  by_cases empty : t=0
  · exact ⟨.inl j,by rw [loc,index];omega⟩
  let k : Fin 3 := ⟨(t-1)/10,by omega⟩
  let v : Fin 5 := ⟨(t-1)%10/2,by omega⟩
  have w : t=1+10*k.val+2*v.val ∨ t=1+10*k.val+2*v.val+1 := by
    dsimp only [k,v]
    omega
  rcases w with w|w
  · exact ⟨.inr (false,(j,k),v),by simp [loc,index];omega⟩
  exact ⟨.inr (true,(j,k),v),by simp [loc,index];omega⟩

def read (z : Bits) (a : TotalAssignment) : Data := fun i => a (loc z i)
def write (z : Bits) (a : TotalAssignment) (u : Data) : TotalAssignment :=
  Function.extend (loc z) u a
theorem get (z : Bits) (a : TotalAssignment) (u : Data) : read z (write z a u)=u :=
  funext fun i => (unique z).extend_apply _ _ _
theorem keep (h : i<Overall.N z) (a : TotalAssignment) (u : Data) :
    write z a u i=a i := by
  have e : ¬∃ x, loc z x=i := by
    rintro ⟨x,rfl⟩
    exact (not_lt.mpr (later _ _)) h
  exact Function.extend_apply' _ _ _ e

end
end KnotRoundTrip.Next.Shore.Triplet
