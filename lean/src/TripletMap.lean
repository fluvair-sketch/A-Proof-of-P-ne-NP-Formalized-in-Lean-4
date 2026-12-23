import TripletBoard

/-! An actual order-two coordinate permutation exchanges the
panels and fixes the shared input bits, including the old prefix. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

def swap : Slot → Slot
  | .inl i => .inl i
  | .inr (b,i,k) => .inr (!b,i,k)
def turn (z : Bits) : ℕ → ℕ := Function.extend (loc z) (loc z ∘ swap) id
theorem prefix_fixed (h : i<Overall.N z) : turn z i=i := by
  have e : ¬∃ x, loc z x=i := by
    rintro ⟨x,rfl⟩
    exact (not_lt.mpr (later _ _)) h
  exact Function.extend_apply' _ _ _ e
theorem swaps (z : Bits) (p : Slot) : turn z (loc z p)=loc z (swap p) :=
  (unique z).extend_apply _ _ _
theorem involution (z : Bits) : Function.Involutive (turn z) := by
  intro i
  rcases lt_or_ge i (Overall.N z) with h|h
  · rw [prefix_fixed h,prefix_fixed h]
  obtain ⟨p,rfl⟩ := covers_index h
  rw [swaps,swaps]
  rcases p with i|⟨b,i,k⟩
  · rfl
  simp [swap]
theorem step (b : Bool) (x : Cell) : swap (attach b x)=attach (!b) x := by
  rcases x with (((j|i)|⟨i,v⟩)|⟨i,v⟩)
  · rfl
  · rfl
  · cases v <;> rfl
  cases v <;> rfl
theorem forward (h : accepts d z u) : accepts (!d) z (u ∘ turn z) := by
  refine ⟨Overall.transfer h.1 (fun _ q => congrArg u (prefix_fixed q)),fun b => ?_⟩
  have e : Tandem.mode (!d) b=Tandem.mode d (!b) := by cases d <;> cases b <;> rfl
  have f : (read z (u ∘ turn z)) ∘ attach b=(read z u) ∘ attach (!b) := by
    funext x
    simp only [Function.comp_apply,read,swaps,step]
  rw [e,f]
  exact h.2 _
theorem agrees_at (z : Bits) (d : Bool) (u : TotalAssignment) :
    CNF.evalTotal u (board z d)=true ↔ CNF.evalTotal (u ∘ turn z) (board z (!d))=true := by
  rw [truth,truth]
  refine ⟨forward,fun h => ?_⟩
  have x := forward h
  have y : (u ∘ turn z) ∘ turn z=u := funext fun i => congrArg u (involution z i)
  rwa [y,Bool.not_not] at x

end
end KnotRoundTrip.Next.Shore.Triplet
