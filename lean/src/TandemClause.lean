import TandemCover

/-! Each private clause has three distinct copies. Prescribing
two bits always leaves an untouched way of satisfying it. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}

abbrev Place := ℕ × Fin 3
abbrev Core := ℕ ⊕ Place
abbrev Port := Core ⊕ (Place × Bool)
def letter (r : Block) (i : Fin 3) := if i=0 then r.first else if i=1 then r.second else r.third
def code (f : ℕ → Block) (i : Place) := letter (f i.1) i.2
def reference (d : Bool) (f : ℕ → Block) (i : Place) : Core :=
  if d then .inl (code f i).var else .inr i
def clauses (d : Bool) (f : ℕ → Block) (n : ℕ) (x : Core → Bool) :=
  ∀ j<n, d=true → ∃ i : Fin 3, x (.inr (j,i))=(code f (j,i)).sign
def panel (d : Bool) (f : ℕ → Block) (n : ℕ) (x : Port → Bool) :=
  clauses d f n (fun i => x (.inl i)) ∧
    ∀ j<n, ∀ i : Fin 3, (x (.inr ((j,i),false)) ^^ x (.inr ((j,i),true)))=
      x (.inl (reference d f (j,i)))

theorem third (x y : Core) (j : ℕ) :
    ∃ i : Fin 3, (Sum.inr (j,i) : Core)≠x ∧ (Sum.inr (j,i) : Core)≠y := by
  let side (x : Core) : Fin 3 := Sum.elim (fun _ => 0) Prod.snd x
  have choose (u v : Fin 3) : ∃ i : Fin 3, i≠u ∧ i≠v := by revert u v;decide
  obtain ⟨i,g,h⟩ := choose (side x) (side y)
  exact ⟨i,fun k => g (congrArg side k),fun k => h (congrArg side k)⟩

theorem copies (d : Bool) (f : ℕ → Block) (n : ℕ) : Covers (clauses d f n) := by
  intro x y u v h
  let base : Core → Bool := Sum.elim (fun _ => false) (fun i => (code f i).sign)
  let r : Core → Bool := fun i => if i=x then u else if i=y then v else base i
  refine ⟨r,?_,by simp [r],?_⟩
  · intro j _ _
    obtain ⟨i,l,e⟩ := third x y j
    exact ⟨i,by simp only [r,ite_eq_right l,ite_eq_right e];rfl⟩
  by_cases k : y=x
  · exact (if_pos k).trans (h k.symm)
  simp [r,k]

theorem complete (d : Bool) (f : ℕ → Block) (n : ℕ) : Covers (panel d f n) := by
  intro i j x y h
  obtain ⟨t,⟨p,q⟩,u,v⟩ := pairs (copies d f n) (reference d f) i j x y h
  exact ⟨t,⟨p,fun _ _ _ => q _⟩,u,v⟩

def common (f : ℕ → Block) (n : ℕ) (x : ℕ → Bool) :=
  ∀ j<n, ∃ i : Fin 3, x (code f (j,i)).var=(code f (j,i)).sign

theorem recover {v : Port → Bool} (r : panel true f n v) (s : panel false f n v) :
    common f n (fun i => v (.inl (.inl i))) := by
  intro j h
  obtain ⟨i,k⟩ := r.1 j h rfl
  exact ⟨i, (r.2 j h i).symm.trans ((s.2 j h i).trans k)⟩

theorem assign {u : ℕ → Bool} (g : common f n u) :
    ∃ v, panel true f n v ∧ panel false f n v := by
  let base : Core → Bool := Sum.elim u (fun i => u (code f i).var)
  let v := extend base (reference true f) (fun _ => false)
  have same : ∀ i, base (reference false f i)=base (reference true f i) := fun _ => rfl
  have e (d) : panel d f n v := by
    constructor
    · intro j h _
      exact g j h
    intro j _ i
    have k : link (fun _ => True) (reference true f) v := valid trivial _ _
    cases d
    · exact (k.2 (j,i)).trans (same _).symm
    exact k.2 _
  exact ⟨v,e _,e _⟩

end
end KnotRoundTrip.Next.Shore.Tandem
