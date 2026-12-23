import TandemClause

/-! Every position after the visible board prefix belongs to
exactly one of the two panels. Each block has one source and
three triples, one per literal occurrence. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}

def position : Port → ℕ
  | .inl (.inl i) => 10*i
  | .inl (.inr (j,k)) => 10*j+1+3*k.val
  | .inr ((j,k),false) => 10*j+2+3*k.val
  | .inr ((j,k),true) => 10*j+3+3*k.val
def loc (z : Bits) (b : Bool) (p : Port) := Overall.N z+2*position p+b.toNat
def number (z : Bits) (p : Bool × Port) := loc z p.1 p.2
theorem later (z : Bits) (i : Bool × Port) : Overall.N z≤number z i := by
  unfold number loc;omega

theorem injective : Function.Injective position := by
  rintro ((i|⟨j,r⟩)|⟨⟨k,s⟩,b⟩) ((p|⟨q,t⟩)|⟨⟨m,u⟩,d⟩) g
  all_goals try cases b
  all_goals try cases d
  all_goals simp only [position,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff] at *
  all_goals first | omega | exact ⟨⟨by omega,by omega⟩,True.intro⟩

theorem surjective : Function.Surjective position := by
  intro u
  let j := u/10
  have h : u%10+10*j=u := Nat.mod_add_div _ _
  let k : Fin 10 := ⟨u%10,Nat.mod_lt _ (by decide)⟩
  change k.val+10*j=u at h
  clear_value k
  fin_cases k
  · exact ⟨.inl (.inl j),by simpa [position] using h⟩
  · exact ⟨.inl (.inr (j,0)),by simp [position];simp at h;omega⟩
  · exact ⟨.inr ((j,0),false),by simp [position];simp at h;omega⟩
  · exact ⟨.inr ((j,0),true),by simp [position];simp at h;omega⟩
  · exact ⟨.inl (.inr (j,1)),by simp [position];simp at h;omega⟩
  · exact ⟨.inr ((j,1),false),by simp [position];simp at h;omega⟩
  · exact ⟨.inr ((j,1),true),by simp [position];simp at h;omega⟩
  · exact ⟨.inl (.inr (j,2)),by simp [position];simp at h;omega⟩
  · exact ⟨.inr ((j,2),false),by simp [position];simp at h;omega⟩
  exact ⟨.inr ((j,2),true),by simp [position];simp at h;omega⟩

theorem unique (z : Bits) : Function.Injective (number z) := by
  rintro ⟨b,x⟩ ⟨d,y⟩ g
  cases b <;> cases d <;> simp [number,loc] at g ⊢
  all_goals first | omega | exact injective (by omega)
theorem covers (h : Overall.N z ≤ i) : ∃ x, number z x=i := by
  obtain ⟨x,t⟩ := surjective ((i-Overall.N z)/2)
  rcases (show i-Overall.N z=2*position x ∨ i-Overall.N z=2*position x+1 by omega) with g|g
  · exact ⟨(false,x),by simp [number,loc];omega⟩
  exact ⟨(true,x),by simp [number,loc];omega⟩

abbrev Values := Bool × Port → Bool
def read (z : Bits) (a : TotalAssignment) : Values := fun i => a (number z i)
def write (z : Bits) (a : TotalAssignment) (u : Values) : TotalAssignment :=
  Function.extend (number z) u a

theorem get (z : Bits) (a : TotalAssignment) (u : Values) :
    read z (write z a u)=u := by
  exact funext fun i => (unique z).extend_apply _ _ _
theorem keep (h : i<Overall.N z) (a : TotalAssignment) (u : Values) :
    write z a u i=a i := by
  have e : ¬∃ x, number z x=i := by
    rintro ⟨x,rfl⟩
    exact (not_lt.mpr (later _ _)) h
  exact Function.extend_apply' _ _ _ e

end
end KnotRoundTrip.Next.Shore.Tandem
