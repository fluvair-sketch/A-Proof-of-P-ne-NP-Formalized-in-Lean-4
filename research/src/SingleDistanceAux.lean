import SingleDistanceInput

/-! With the gate required, the very last unit fixes x to 1.
Each previous copy, although tautological on its own, then forces
both actual Tseitin variables to zero. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

namespace Edit
variable {n k : ℕ}
open Overall.Expand (family guard start)

def check (n i : ℕ) (a : TotalAssignment) :=
  CNF.evalTotal a (CNF.to3Aux i (family (input n))).1=true
theorem base (u : a 3=true) (v : a 2=true) :
    check 0 i a ↔ a 6=true := by
  change CNF.evalTotal a (CNF.to3Aux i (family [last])).1=true ↔ _
  rw [last,Overall.Expand.split]
  have k : CNF.evalTotal a (CNF.to3Aux (i+2) (family [])).1=true := rfl
  simp only [k,u,v,Lit.mapVar,Lit.pos,Lit.evalTotal,beq_iff_eq,zero_add,true_and,and_true]
  grind
theorem unit {i : ℕ} :
    check (n+1) i a ↔
    (a 3=false ∨ a 6=true ∨ a i=true) ∧
    (a i=false ∨ a 6=false ∨ a (i+1)=true) ∧
    (a (i+1)=false ∨ a 6=false ∨ a 2=false) ∧
    check n (i+2) a := by
  rw [check,step,copy,Overall.Expand.split]
  simp only [Lit.mapVar,Lit.pos,Lit.negVar,Lit.evalTotal,beq_iff_eq,zero_add,check]

theorem force (u : a 3=true) (v : a 2=true) :
    check n i a ↔ a 6=true ∧ ∀ j<2*n, a (i+j)=false := by
  induction n generalizing i with
  | zero => simp [base u v]
  | succ n ih =>
    rw [unit,ih]
    constructor
    · rintro ⟨_,k,l,r,w⟩
      have x : a (i+1)=false := by grind
      have y : a i=false := by grind
      refine ⟨r,fun j g => ?_⟩
      rcases j with _|(_|j)
      · exact y
      · exact x
      rw [show i+(j+2)=i+2+j by omega]
      exact w _ (by omega)
    rintro ⟨r,w⟩
    refine ⟨.inr (.inl r),.inl (w 0 (by omega)),.inl (w 1 (by omega)),r,?_⟩
    intro j l;rw [show i+2+j=i+(j+2) by omega];exact w _ (by omega)

def valid (z : Bits) (b : Bool) (u : TotalAssignment) :=
  CNF.evalTotal u (formula z)=true ∧ u (Overall.N z)=b ∧
    marks (data z u) true true true false false true

theorem truth (g : target z b w) : valid z b (Assignment.get w) :=
  ⟨word g,g.2⟩
theorem active (g : valid (page n) false a) :
    data (page n) a 5=true ∧ data (page n) a 6=true ∧
    check n (beginAt n) (skip 3 (data (page n) a)) := by
  obtain ⟨f,k,s,t,h,_,_,l⟩ := g
  obtain ⟨_,⟨_,_,r,q,e⟩,y⟩ := (reads _ _).mp f
  rw [(board n).2.2.2] at y
  exact ⟨e k (q s t),r h l,y⟩
theorem forced (g : valid (page n) false a) :
    data (page n) a 5=true ∧ ∀ j<2*n, data (page n) a (beginAt n+j+3)=false := by
  obtain ⟨p,q,r⟩ := active g
  exact ⟨p,((force (a:=skip 3 (data (page n) a)) q p).mp r).2⟩

end Edit

end
end KnotRoundTrip.Next.Shore.Apex.Single
