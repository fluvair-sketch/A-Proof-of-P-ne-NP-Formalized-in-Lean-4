import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-! A directed literal records a bit and its value. A dependency is witnessed by two actual inputs differing in just one bit. We use the global interaction graph, not the graph at one fixed assignment. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

abbrev Bits (I : Type) := I → Bool
abbrev Atom (I : Type) := I × Bool
abbrev Network (I : Type) := Bits I → Bits I
variable {I : Type} {u v : Atom I} {i : I} {f : Network I} {x y : Bits I}

def toggle (x y : Bits I) (i : I) :=
  x i≠y i ∧ ∀ j, j≠i → x j=y j
def edge (f : Network I) (u v : Atom I) :=
  ∃ x y, toggle x y u.1 ∧ x u.1=u.2 ∧ f x v.1=v.2 ∧ f x v.1≠f y v.1
def opp (u : Atom I) : Atom I := (u.1,!u.2)
def reaches (f : Network I) := Relation.ReflTransGen (edge f)
def negative (f : Network I) := ∃ u, reaches f u (opp u)

theorem reverse (h : edge f u v) : edge f (opp u) (opp v) := by
  obtain ⟨x,y,⟨d,w⟩,a,g,l⟩ := h
  have r : ∀ b c : Bool, b≠c → c=(!b) := by decide
  exact ⟨y,x,⟨d.symm,fun _ q => (w _ q).symm⟩,by rw [opp,←a];exact r _ _ d,
    by rw [opp,←g];exact r _ _ l,l.symm⟩

theorem single_bit (G : Bits I → Bool) (S : Finset I) (outside : ∀ j, j∉S → x j=y j)
    (d : G x≠G y) :
    ∃ i, x i≠y i ∧ ∃ a b, toggle a b i ∧ a i=x i ∧ G a=G x ∧ G a≠G b := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    exact (d (congrArg G (funext fun i => outside _ (Finset.notMem_empty _)))).elim
  | @insert i S e ih =>
    let z := Function.update x i (y i)
    have same : z i=y i := Function.update_self _ _ _
    have old (j) (g : j≠i) : z j=x j := Function.update_of_ne g _ _
    by_cases a : G x=G z
    · have rest (j) (u : j∉S) : z j=y j := by
        by_cases w : j=i
        · rw [w];exact same
        rw [old j w]
        exact outside j (by simp [u,w])
      obtain ⟨j,h,b,c,r,t,s,g⟩ := ih rest (a ▸ d)
      have ne : j≠i := by rintro rfl;exact h same
      rw [old j ne] at h t
      exact ⟨j,h,b,c,r,t,s.trans a.symm,g⟩
    have diff : x i≠y i := by
      intro p
      have l : x=z := funext fun j => by
        by_cases h : j=i
        · rw [h,same,p]
        exact (old j h).symm
      exact a (congrArg G l)
    exact ⟨i,diff,x,z,⟨fun v => diff (v.trans same),fun j q => (old j q).symm⟩,rfl,rfl,a⟩

theorem source [Fintype I] {j : I} (d : f x j≠f y j) :
    ∃ i, x i≠y i ∧ edge f (i,x i) (j,f x j) := by
  obtain ⟨i,a,e⟩ := single_bit (x:=x) (y:=y) (fun v => f v j) Finset.univ
    (fun k h => (h (Finset.mem_univ _)).elim) d
  exact ⟨i,a,e⟩

end
end KnotRoundTrip.Next.Feedback
