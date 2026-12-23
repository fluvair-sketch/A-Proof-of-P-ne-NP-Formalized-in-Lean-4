import PickUniform

/-! Pairwise extensions survive adding arbitrary families of
parity equations of the form r ⊕ s = an existing coordinate.
Different occurrences receive distinct fresh pairs. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

variable {X I : Type} {A : (X → Bool) → Prop}
def Covers (A : (X → Bool) → Prop) :=
  ∀ i j u v, (i=j → u=v) → ∃ a, A a ∧ a i=u ∧ a j=v
def link (A : (X → Bool) → Prop) (q : I → X) (a : X ⊕ (I × Bool) → Bool) :=
  A (fun x => a (.inl x)) ∧ ∀ i, (a (.inr (i,false)) ^^ a (.inr (i,true)))=a (.inl (q i))
def share (y z b : Bool) := if b then y ^^ z else y
def extend (a : X → Bool) (q : I → X) (y : I → Bool) : X ⊕ (I × Bool) → Bool
  | .inl i => a i
  | .inr (i,b) => share (y i) (a (q i)) b
theorem valid {a : X → Bool} (g : A a) (q : I → X) (y : I → Bool) :
    link A q (extend a q y) := by
  refine ⟨g,fun i => ?_⟩
  cases h : y i <;> cases k : a (q i) <;> simp [extend,share,h,k]
theorem twice (y z b : Bool) : share (share y z b) z b=y := by
  cases y <;> cases z <;> cases b <;> rfl
theorem one (g : Covers A) (i : X) (u : Bool) : ∃ a, A a ∧ a i=u := by
  obtain ⟨a,k,q,_⟩ := g i i u u (fun _ => rfl)
  exact ⟨a,k,q⟩

theorem old_new (g : Covers A) (q : I → X) (i : X) (j : I) (b u v : Bool) :
    ∃ a, link A q a ∧ a (.inl i)=u ∧ a (.inr (j,b))=v := by
  obtain ⟨a,k,e⟩ := one g i u
  exact ⟨_,valid k q (fun _ => share v (a (q j)) b),e,twice _ _ _⟩

theorem pairs (g : Covers A) (q : I → X) : Covers (link A q) := by
  rintro (i|⟨i,b⟩) (j|⟨j,c⟩) u v h
  · obtain ⟨a,k,x,y⟩ := g i j u v (fun e => h (congrArg Sum.inl e))
    exact ⟨_,valid k q (fun _ => false),x,y⟩
  · exact old_new g q i j c u v
  · obtain ⟨a,k,y,x⟩ := old_new g q j i b v u
    exact ⟨a,k,x,y⟩
  by_cases same : i=j
  · subst j
    obtain ⟨a,k,x⟩ := one g (q i) (u ^^ v)
    refine ⟨_,valid k q (fun _ => share u (a (q i)) b),twice _ _ _,?_⟩
    change share (share u (a (q i)) b) (a (q i)) c=v
    by_cases e : b=c
    · subst c;exact (twice _ _ _).trans (h rfl)
    rw [x]
    cases b <;> cases c <;> cases u <;> cases v <;> first | rfl | contradiction
  obtain ⟨a,k,_⟩ := one g (q i) u
  let y := fun t : I => if t=i then share u (a (q i)) b else share v (a (q j)) c
  exact ⟨_,valid k q y,by simp [extend,y,twice],by simp [extend,y,Ne.symm same,twice]⟩

end
end KnotRoundTrip.Next.Shore.Tandem
