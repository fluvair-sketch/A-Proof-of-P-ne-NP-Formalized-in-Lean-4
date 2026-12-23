import TandemSource
import TandemLayout

/-! The even and odd panels trade roles. Every pair of wishes
outside the fixed product still extends; the visible prefix is
readable in full and is never used as hidden advice. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {u v : TotalAssignment} {s : Values}

def mode (d b : Bool) : Bool := decide (d=b)
def double (d : Bool) (z : Bits) (s : Values) :=
  ∀ b, panel (mode d b) (formula z) (span z) (fun x => s (b,x))
def accepts (d : Bool) (z : Bits) (u : TotalAssignment) :=
  Overall.legal z u ∧ double d z (read z u)

theorem all_pairs (d : Bool) (z : Bits) : Covers (double d z) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ x y eqxy
  have ok (b) := complete (mode d b) (formula z) (span z)
  by_cases e : b=c
  · subst c
    obtain ⟨a,g,k,l⟩ := ok b i j x y (fun eq => eqxy (congrArg (Prod.mk b) eq))
    have aux (c) : ∃ v, panel (mode d c) (formula z) (span z) v :=
      (one (ok c) i x).imp (fun _ => And.left)
    choose v h using aux
    refine ⟨fun p => if p.1=b then a p.2 else v p.1 p.2,fun q => ?_,by simpa using k,by simpa using l⟩
    by_cases q₀ : q=b
    · subst q;simpa using g
    simpa [q₀] using h q
  obtain ⟨a,p,k⟩ := one (ok b) i x
  obtain ⟨v,q,l⟩ := one (ok c) j y
  refine ⟨fun t => if t.1=b then a t.2 else v t.2,fun t => ?_,
    by simpa using k,by simpa [Ne.symm e] using l⟩
  by_cases h : t=b
  · subst t;simpa using p
  have w : t=c := by cases b <;> cases c <;> cases t <;> first | rfl | contradiction
  subst t;simpa [Ne.symm e] using q

theorem either (z : Bits) (i : ℕ) : ∃ x, Overall.N z ≤ i → number z x=i := by
  by_cases h : Overall.N z ≤ i
  · obtain ⟨x,g⟩ := covers h
    exact ⟨x,fun _ => g⟩
  exact ⟨(false,.inl (.inl 0)),fun k => (h k).elim⟩

theorem install (d : Bool) (p : Overall.legal z u) (i j : ℕ) :
    ∃ v, accepts d z v ∧ v i=u i ∧ v j=u j := by
  obtain ⟨x,g⟩ := either z i
  obtain ⟨y,h⟩ := either z j
  obtain ⟨a,s,e,f⟩ := all_pairs d z x y (read z u x) (read z u y) (fun l => congrArg _ l)
  have locate (k : ℕ) (r) (m : Overall.N z ≤ k → number z r=k) (q : a r=read z u r) :
      write z u a k=u k := by
    rcases lt_or_ge k (Overall.N z) with l|l
    · exact keep l _ _
    rw [←m l]
    exact (congrFun (get z u a) r).trans q
  exact ⟨write z u a,⟨Overall.transfer p (fun _ t => keep t u a),by rw [get];exact s⟩,
    locate _ x g e,locate _ y h f⟩

theorem two (d : Bool) (z : Bits) (i j : ℕ) (a b : Bool) :
    (∃ u, accepts d z u ∧ u i=a ∧ u j=b) ↔
    ∃ u, Overall.legal z u ∧ u i=a ∧ u j=b := by
  constructor
  · rintro ⟨u,h,t,v⟩
    exact ⟨u,h.1,t,v⟩
  rintro ⟨u,h,rfl,rfl⟩
  exact install d h i j

theorem both (z : Bits) :
    (∃ u, accepts true z u ∧ accepts false z u) ↔ Overall.clean z ∧ test z := by
  constructor
  · rintro ⟨u,p,q⟩
    exact ⟨Overall.possible p.1,(exact z).mp ⟨_,recover (p.2 true) (q.2 true)⟩⟩
  rintro ⟨ok,k⟩
  obtain ⟨a,s⟩ := (exact z).mpr k
  obtain ⟨v,h,g⟩ := assign s
  let r : Values := fun p => v p.2
  let u := write z (Overall.best z) r
  have l (d) : accepts d z u := by
    refine ⟨Overall.transfer (Overall.highest ok) (fun _ t => keep t _ _),?_⟩
    unfold u
    rw [get]
    intro b
    cases mode d b
    · exact g
    exact h
  exact ⟨u,l _,l _⟩

end
end KnotRoundTrip.Next.Shore.Tandem
