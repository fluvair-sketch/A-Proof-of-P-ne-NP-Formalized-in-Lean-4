import TwinGuard

/-! The cap is sensitive to a short word ending in the true/false
pair delimiter. If the next payload bit is zero in every continuation,
the old two-bit payload is already lexicographically optimal. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (best candidate)
open scoped Classical
noncomputable section
variable {m : W}

theorem low_word (L : ℕ) (u i : Bool) (w : W) (h : u=true → i=true)
    (zero : u=i → Assignment.get w 0=false) :
    Shape.encode L (u::true::w) ≤ Shape.encode L [i,true] := by
  by_cases eq : u=i
  · subst u
    have n := zero rfl
    cases w with
    | nil => exact le_rfl
    | cons b w =>
      change b=false at n;subst b
      simp only [Shape.encode,doubleBits_cons,List.cons_append,show doubleBits []=[] from rfl,List.nil_append]
      apply le_of_lt
      exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
        (List.Lex.rel (by decide : false<true))))))
  obtain ⟨rfl,rfl⟩ := (by decide : ∀ x y : Bool, x≠y → (x=true → y=true) →
    x=false ∧ y=true) _ _ eq h
  simp only [Shape.encode,doubleBits_cons,List.cons_append]
  exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))

theorem higher_word (L : ℕ) (i : Bool) (w : W) :
    Shape.encode L [i,true] < Shape.encode L (i::true::true::w) := by
  simp only [Shape.encode,doubleBits_cons,List.cons_append,show doubleBits []=[] from rfl,List.nil_append]
  exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
    (List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide : false<true)))))))

theorem above (t : ThreeSAT.Witness m []) (h : Guard.first m) (i : Bool) {a : W}
    (top : best (text m i) a) : ticket m i < a := by
  obtain ⟨w,u⟩ := activation t h i
  rw [ticket_at m i i]
  exact (higher_word _ i w).trans_le (top.2 _ (Shape.accepted u))

theorem lower (t : ThreeSAT.Witness m []) (h : ¬Guard.first m) (i : Bool) :
    best (text m i) (ticket m i) := by
  obtain ⟨a,hi,_⟩ := Thread.max_unique (text m i)
  have yes : text m i∈ThreeSAT.language :=
    (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,carry t i i id⟩
  have ne : a≠Shores.repeated (text m i) false := by
    intro q
    have v := (Thread.answer hi).1.mpr yes
    rw [q,Shores.repeated_side] at v;contradiction
  obtain ⟨ok,c⟩ := Shape.canonical hi ne
  obtain ⟨φ,e,l,_⟩ := from_empty t
  have s := ((check (direct e l) l i _).mp ok).2.2
  have lt : a≤ticket m i := by
    rw [ticket_at m i i]
    refine c.le.trans ?_
    generalize Shores.payload a=w at s ok ⊢
    obtain _|⟨u,_|⟨b,w⟩⟩ := w
    · exact (Bool.false_ne_true s.1).elim
    · exact (Bool.false_ne_true s.1).elim
    have v : b=true := s.1
    subst b
    refine low_word _ _ _ _ s.2 ?_
    intro e
    subst u
    cases w with
    | nil => rfl
    | cons y ys =>
      cases y
      · rfl
      exact (h (descendant t ok)).elim
  have same := le_antisymm lt (hi.2 _ (present t i i id).1)
  exact same ▸ hi

theorem named (z : W) (i : Bool) :
    best (text (Guard.word z) i) (ticket (Guard.word z) i) ↔ z∉SAT.language := by
  rw [←Guard.depends]
  exact ⟨fun top yes => (lt_irrefl _) (above (Guard.empty z) yes i top),
    fun no => lower (Guard.empty z) no i⟩

theorem between (m : W) : ticket m false<ticket m true := by
  simp only [ticket,Shape.encode,doubleBits_cons,List.cons_append]
  exact List.Lex.cons (List.Lex.rel (by decide : false<true))
end
end KnotRoundTrip.Next.Twin
