import QuartetDeck

/-! Assign four rows to every window. Either parity is available for the central all-control window. The private-label tables never depend on this parity. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev Window := ℕ × ℕ × ℕ
def marks (w : Window) : Finset ℕ := {w.1,w.2.1,w.2.2}
def hub : Window := (0,1,2)
def schedule (e : Bool) : Label → Label → Label → Deck
  | .inl _,.inl _,.inl _ => centre e
  | .inl _,.inl _,.inr p => single p
  | .inl _,.inr p,.inl _ => single p
  | .inr p,.inl _,.inl _ => single p
  | .inl i,.inr p,.inr q => two i p q
  | .inr p,.inl i,.inr q => two i p q
  | .inr p,.inr q,.inl i => two i p q
  | .inr p,.inr q,.inr r => three p q r
theorem symmetric {D : Deck} {x y : Label} (h : agree D x y) : agree D y x := by
  rw [agree,count_symm,score_symm];exact h
theorem swap1 {D : Deck} {x y z : Label} (a : covers D x y z) : covers D y x z := by
  obtain ⟨s,t,u,v,w,k⟩ := a
  exact ⟨t,s,u,symmetric v,k,w⟩
theorem swap2 {D : Deck} {x y z : Label} (a : covers D x y z) : covers D x z y := by
  obtain ⟨s,t,u,v,w,k⟩ := a
  exact ⟨s,u,t,w,v,symmetric k⟩
theorem assigned (e : Bool) (x y z : Label) : covers (schedule e x y z) x y z := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      cases z
      · exact first .. 
      exact second ..
    | inr p =>
      cases z
      · exact swap2 (second ..)
      exact third ..
  | inr p =>
    cases y with
    | inl j =>
      cases z
      · exact swap1 (swap2 (second ..))
      exact swap1 (third ..)
    | inr q =>
      cases z
      · exact swap2 (swap1 (third ..))
      exact fourth ..

def plan (e : Bool) (w : Window) := schedule e (code w.1) (code w.2.1) (code w.2.2)
theorem central (e : Bool) : plan e hub=centre e := rfl
variable {win : Window} {e : Bool}
theorem in_table (i : ℕ) : i∈marks win ↔ i=win.1 ∨ i=win.2.1 ∨ i=win.2.2 := by simp [marks]
theorem listed (l : i∈marks win) : ready (plan e win) (code i) := by
  obtain ⟨a,b,c,_⟩ := assigned e (code win.1) (code win.2.1) (code win.2.2)
  rcases (in_table _).mp l with rfl|rfl|rfl
  · exact a
  · exact b
  exact c
theorem both (u : i∈marks win) (v : j∈marks win) : agree (plan e win) (code i) (code j) := by
  obtain ⟨a,b,c,d,g,f⟩ := assigned e (code win.1) (code win.2.1) (code win.2.2)
  rcases (in_table _).mp u with rfl|rfl|rfl <;> rcases (in_table _).mp v with rfl|rfl|rfl
  · exact a.2
  · exact d
  · exact g
  · exact symmetric d
  · exact b.2
  · exact f
  · exact symmetric g
  · exact symmetric f
  exact c.2

theorem histories (e : Bool) (w : Window) (u : Fin 4) (z : W) :
    history z (marks w) (read (plan e w u)) := by
  have q := (listed (e:=e) (win:=w) (i:=w.1) (by simp [marks])).1 u
  exact realization _ q.1 (fun _ h => ((listed (e:=e) h).1 u).2) z

end
end KnotRoundTrip.Next.AnyTicket.Quartet
