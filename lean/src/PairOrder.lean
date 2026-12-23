import CCanonical

/-! A finite lexicographic embedding for the original non-length-
prefixed certificate suffix. The delimiter 10 lies strictly between
00 and 11. Saturated witnesses extend by ones, shorter witnesses stay
short. This detail is essential when comparing boards of different widths. -/
namespace KnotRoundTrip.Next.Resize
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section

def code (m : ℕ) (w : W) := doubleBits w++true::false::List.replicate (2*(m-w.length)+1) true
def up (m r : ℕ) (w : W) := if w.length=m then w++List.replicate r true else w

theorem empty (m : ℕ) : code m []=true::false::List.replicate (2*m+1) true := rfl
theorem cons (m : ℕ) (w : W) (b : Bool) :
    code (m+1) (b::w)=b::b::code m w := by
  rw [code,doubleBits_cons,List.cons_append,List.cons_append,List.length_cons,Nat.add_sub_add_right]
  rfl
theorem app (n m : ℕ) (b : Bool) (w : W) :
    up (n+1) m (b::w)=b::up n m w := by
  by_cases e : w.length=n <;> simp [up,e]

theorem unframe (n : ℕ) {w : W} (h : w.length≤n) :
    Shape.encode (2*n+4) w=true::code n w := by
  rw [Shape.encode,code,show 2*n+4-(2*w.length+3)=2*(n-w.length)+1 by omega]

theorem first {a b : Bool} {u v : W} (h : a::u ≤ b::v) :
    a < b ∨ (a=b ∧ u≤v) := by
  rcases h.eq_or_lt with e|l
  · obtain ⟨p,rfl⟩ := List.cons.inj e
    exact .inr ⟨p,le_rfl⟩
  change List.Lex (· < ·) (a::u) (b::v) at l
  cases l with
  | rel t => exact .inl t
  | cons t => exact .inr ⟨rfl,le_of_lt t⟩

theorem strip {a : Bool} {u v : W} (h : a::u ≤ a::v) : u≤v :=
  ((first h).resolve_left (lt_irrefl _)).2

theorem fill (n : ℕ) (w : W) (h : w.length≤n) :
    code n w≤code n (List.replicate n true) := by
  induction n generalizing w with
  | zero => have e : w=[] := List.eq_nil_of_length_eq_zero (by omega);rw [e];exact le_rfl
  | succ n ih =>
    rw [List.replicate_succ,cons]
    cases w with
    | nil =>
      rw [empty];exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))
    | cons b w =>
      rw [cons]
      cases b
      · exact le_of_lt (List.Lex.rel (by decide : false<true))
      exact Shape.prepend_le (Shape.prepend_le (ih w (Nat.le_of_succ_le_succ h)))

theorem dominates (n r : ℕ) {u v : W} (h : u.length≤n) (l : v.length≤n+r)
    (e : code n (v.take n)≤code n u) :
    code (n+r) v≤code (n+r) (up n r u) := by
  induction n generalizing u v with
  | zero =>
    have eq : u=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst u;rw [zero_add] at l ⊢
    exact fill _ _ l
  | succ n ih =>
    rw [show n+1+r=n+r+1 by omega] at l ⊢
    cases u with
    | nil =>
      rw [up,ite_eq_right (by simp)]
      cases v with
      | nil => exact le_rfl
      | cons b v =>
        rw [List.take_succ_cons,cons,empty] at e
        rw [cons,empty]
        cases b
        · exact le_of_lt (List.Lex.rel (by decide : false<true))
        exact (Bool.false_ne_true (le_antisymm (by decide : false≤true)
          ((first (strip e)).elim (fun p => p.le) (fun p => p.1.le)))).elim
    | cons a u =>
      rw [app,cons]
      cases v with
      | nil =>
        rw [List.take_nil,empty,cons] at e
        rw [empty]
        cases a
        · have bad := first e
          simp at bad
          exact ((by decide : ¬true<false) bad).elim
        exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))
      | cons b v =>
        rw [List.take_succ_cons,cons,cons] at e
        rw [cons]
        rcases first e with lt|⟨rfl,t⟩
        · exact le_of_lt (List.Lex.rel lt)
        exact Shape.prepend_le (Shape.prepend_le
          (ih (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ l) (strip t)))

theorem inject (n r : ℕ) {u v : W} (h : u.length≤n) (l : v.length≤n)
    (e : up n r u=up n r v) : u=v := by
  have keep (x : W) (q : x.length≤n) : (up n r x).take n=x := by
    unfold up;split
    · rename_i t;rw [←t,List.take_left]
    exact List.take_of_length_le q
  exact (keep u h).symm.trans ((congrArg (List.take n) e).trans (keep v l))
end
end KnotRoundTrip.Next.Resize
