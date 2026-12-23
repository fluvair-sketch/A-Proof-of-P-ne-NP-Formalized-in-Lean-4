import TandemSurvey

/-! Interchange the two panels by a literal coordinate
permutation. The first N positions remain pointwise fixed. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

def turn (z : Bits) : ℕ → ℕ :=
  Function.extend (number z) (fun p => number z (!p.1,p.2)) id
theorem prefix_fixed (h : i<Overall.N z) : turn z i=i := by
  have e : ¬∃ x, number z x=i := by
    rintro ⟨x,rfl⟩
    exact (not_lt.mpr (later _ _)) h
  exact Function.extend_apply' _ _ _ e
theorem swaps (z : Bits) (b : Bool) (p : Port) :
    turn z (loc z b p)=loc z (!b) p :=
  (unique z).extend_apply _ _ (b,p)
theorem involution (z : Bits) : Function.Involutive (turn z) := by
  intro i
  rcases lt_or_ge i (Overall.N z) with h|h
  · rw [prefix_fixed h,prefix_fixed h]
  obtain ⟨⟨b,p⟩,rfl⟩ := covers h
  rw [number,swaps,swaps,Bool.not_not]
def perm (z : Bits) : Equiv.Perm ℕ := Function.Involutive.toPerm _ (involution z)
theorem transfer (h : accepts d z u) : accepts (!d) z (u ∘ turn z) := by
  refine ⟨Overall.transfer h.1 (fun i g => congrArg u (prefix_fixed g)),fun b => ?_⟩
  have e : mode (!d) b=mode d (!b) := by cases d <;> cases b <;> rfl
  have f : (fun x => read z (u ∘ turn z) (b,x))=(fun x => read z u (!b,x)) := by
    funext x
    exact congrArg u (swaps _ _ _)
  rw [e,f]
  exact h.2 _
def matching (d : Bool) (z : Bits) :
    {u // accepts d z u} ≃ {u // accepts (!d) z u} where
  toFun x := ⟨_,transfer x.2⟩
  invFun x := ⟨x.val ∘ turn z,by
    have g := transfer x.2
    rw [Bool.not_not] at g;exact g⟩
  left_inv x := Subtype.ext (funext (fun i => congrArg x.val (involution z i)))
  right_inv x := Subtype.ext (funext (fun i => congrArg x.val (involution z i)))

end
end KnotRoundTrip.Next.Shore.Tandem
