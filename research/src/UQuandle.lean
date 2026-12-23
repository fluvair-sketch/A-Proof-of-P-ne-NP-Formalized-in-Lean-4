import USelect

/-! A single involutory quandle of order 735. Its two parts are the
15 transpositions and the 720 points of the left regular S₆-set.
A passive colour acts trivially, including on another passive colour. -/
namespace KnotRoundTrip.Next.Universal.Palette
open Frame
abbrev Edge := {x : S // Active x}
abbrev Shade := Edge ⊕ S

def pair : Fin 15 → V × V
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (0,4) | 4 => (0,5)
  | 5 => (1,2) | 6 => (1,3) | 7 => (1,4) | 8 => (1,5)
  | 9 => (2,3) | 10 => (2,4) | 11 => (2,5)
  | 12 => (3,4) | 13 => (3,5) | 14 => (4,5)

def label (i : Fin 15) := t (pair i).1 (pair i).2
def edge (i : Fin 15) : Edge :=
  ⟨label i,_,_,(by decide +kernel : ∀ j, (pair j).1≠(pair j).2) i,rfl⟩

theorem indexing : Function.Bijective edge := by
  have clean : ∀ i j, (∀ k, label i k=label j k) → i=j := by decide +kernel
  have cover : ∀ x y : V, x≠y → ∃ i, (pair i=(x,y) ∨ pair i=(y,x)) := by decide +kernel
  constructor
  · intro i j e
    exact clean _ _ (fun k => congrArg (fun u : Edge => u.val k) e)
  rintro ⟨z,x,y,ne,rfl⟩
  obtain ⟨i,e|e⟩ := cover x y ne
  · refine ⟨i,Subtype.ext ?_⟩
    change label i=t x y
    rw [label,e]
  · refine ⟨i,Subtype.ext ?_⟩
    change label i=t x y
    rw [label,e,rev]

noncomputable def labels : Fin 15 ≃ Edge := Equiv.ofBijective _ indexing
noncomputable instance finiteEdge : Fintype Edge := Fintype.ofEquiv _ labels

theorem order : Fintype.card Shade=735 := by
  rw [Fintype.card_sum,← Fintype.card_congr labels,Fintype.card_fin,Fintype.card_perm,
    Fintype.card_fin]
  rfl

def flux : Shade → S := Sum.elim Subtype.val (fun _ => 1)
def move (x : S) : Shade → Shade
  | .inl a => .inl ⟨conj x a.val,transported a.property x⟩
  | .inr y => .inr (x*y)
def op (a b : Shade) : Shade := move (flux a) b
def B (a b : Shade) : Shade × Shade := (op a b,a)

theorem forget (x : S) (a : Shade) : flux (move x a)=conj x (flux a) := by
  cases a <;> simp [flux,move,conj]
theorem follow (x y : S) (a : Shade) : move x (move y a)=move (x*y) a := by
  cases a <;> simp [move,nest,mul_assoc]
theorem idle (a : Shade) : move 1 a=a := by cases a <;> simp [move,conj]
theorem order2 (a : Shade) : flux a*flux a=1 := by
  cases a with
  | inl a => exact square a.property
  | inr a => exact one_mul _
theorem trivial (a : Shade) (x : S) : op (.inr x) a=a := idle a
theorem idempotent (a : Shade) : op a a=a := by
  cases a <;> simp [op,move,flux,conj]
theorem twice (a b : Shade) : op a (op a b)=b := by
  rw [op,op,follow,order2,idle]
theorem distribute (a b c : Shade) : op a (op b c)=op (op a b) (op a c) := by
  unfold op
  rw [forget,follow,follow,conj,inv_mul_cancel_right]
theorem inverse (a b : Shade) : (B a b).2=a ∧ op (B a b).2 (B a b).1=b :=
  ⟨rfl,twice _ _⟩
theorem action (a : Edge) (x : S) : B (B (.inl a) (.inr x)).1 (B (.inl a) (.inr x)).2=
    (.inl a,.inr (a.val*x)) := by
  exact Prod.ext (trivial (.inl a) (a.val*x)) rfl
theorem swatch (a b : Shade) : flux (B a b).1*flux (B a b).2=flux a*flux b := by
  simp only [B,op,forget,conj,inv_mul_cancel_right]
end KnotRoundTrip.Next.Universal.Palette
