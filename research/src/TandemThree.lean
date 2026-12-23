import TandemParity

/-! Sharpness of binary support. For literal 3-CNF, agreement
of all three-coordinate supports already forces exact agreement
of the complete solution relation. No time bound is involved. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

variable {φ ψ : CNF}
def triple (φ : CNF) (i j k : ℕ) (a b c : Bool) :=
  ∃ u, CNF.evalTotal u φ=true ∧ u i=a ∧ u j=b ∧ u k=c
def spectrum (φ ψ : CNF) :=
  ∀ i j k a b c, triple φ i j k a b c → triple ψ i j k a b c

theorem sharp (h : ψ.Is3CNF) :
    spectrum φ ψ ↔ ∀ u, CNF.evalTotal u φ=true → CNF.evalTotal u ψ=true := by
  constructor
  · intro q u e
    rw [CNF.evalTotal,List.all_eq_true]
    intro s t
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (h s t)
    obtain ⟨y,f,l,m,r⟩ := q a.var b.var c.var _ _ _ ⟨u,e,rfl,rfl,rfl⟩
    have g := List.all_eq_true.mp f _ t
    simp only [Clause.evalTotal,List.any_cons,Lit.evalTotal,l,m,r] at g ⊢
    exact g
  rintro q _ _ _ _ _ _ ⟨u,e,x,y,z⟩
  exact ⟨u,q u e,x,y,z⟩

theorem enough (a : φ.Is3CNF) (b : ψ.Is3CNF) :
    (∀ i j k x y z, triple φ i j k x y z ↔ triple ψ i j k x y z) ↔
      ∀ u, CNF.evalTotal u φ=true ↔ CNF.evalTotal u ψ=true := by
  constructor
  · intro f u
    exact ⟨(sharp b).mp (fun _ _ _ _ _ _ => (f _ _ _ _ _ _).mp) u,
      (sharp a).mp (fun _ _ _ _ _ _ => (f _ _ _ _ _ _).mpr) u⟩
  intro e i j k x y z
  exact ⟨(sharp b).mpr (fun u => (e u).mp) i j k x y z,
    (sharp a).mpr (fun u => (e u).mpr) i j k x y z⟩

end
end KnotRoundTrip.Next.Shore.Tandem
