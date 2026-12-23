import AnyThin

/-! Only the omitted, unobserved copy is overwritten. Its one complete certificate works in all of its clauses. No original input or SAT oracle is available to the eventual witness reader. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Fourth (letter)
variable {p q : Key}
def work (z : W) (u : TotalAssignment) (j : ℕ) (i : ℕ) :=
  if i=0 then u j else if i=3 then decide (u (letter z j 0).var≠(letter z j 0).sign) else true
def fill (z : W) (p : Key) (a u : TotalAssignment) : TotalAssignment := fun i =>
  if 3 ≤ i ∧ home i=p then work z u (row i) (part i) else a i

theorem top (z : W) (p : Key) (a u : TotalAssignment) : key (fill z p a u)=key a := rfl
theorem unchanged (t : freeAt p i) : fill z p a u i=a i :=
  ite_eq_right (fun e => t e.1 e.2)
theorem other (h : q≠p) (j : ℕ) (l : i<4) : fill z p a u (cell q j i)=a (cell q j i) :=
  unchanged (fun _ => by rw [(at_cell q j l).2.1];exact h)
theorem main_cell (j : ℕ) (l : i<4) : fill z p a u (cell p j i)=work z u j i := by
  obtain ⟨e,h,j',r⟩ := at_cell p j l
  rw [fill,ite_eq_left ⟨e,h⟩,j',r]
theorem filled (v : partialOK z p a) (h : Tandem.common (Tandem.formula z) (Tandem.span z) u) :
    ok z (fill z p a u) := by
  intro q j k
  by_cases b : q=p
  · subst q
    simp only [valid,hit,data,main_cell _ (show 0<4 by decide),main_cell _ (show 1<4 by decide),
      main_cell _ (show 2<4 by decide),main_cell _ (show 3<4 by decide),work,gate,top,v.1]
    norm_num
    refine ⟨Classical.em _,?_⟩
    obtain ⟨i,w⟩ := h j k
    fin_cases i
    · exact fun f => (f w).elim
    · exact fun _ => Or.inl w
    exact fun _ => Or.inr w
  simp only [valid,hit,data,other b _ (show 0<4 by decide),other b _ (show 1<4 by decide),
    other b _ (show 2<4 by decide),other b _ (show 3<4 by decide),top]
  exact v.2 _ b _ k

theorem trivial_part (z : W) (p : Key) :
    partialOK z p (thin z ∅ (fun _ => false) p) :=
  ⟨selector ..,fun _ h _ _ => idle h (by simp [marked])⟩
theorem extends_from (v : partialOK z p a) (s : Tandem.test z) :
    ∃ b, ok z b ∧ ∀ i, freeAt p i → b i=a i := by
  obtain ⟨u,q⟩ := (Tandem.exact z).mpr s
  exact ⟨_,filled v q,fun _ h => unchanged h⟩
theorem yes (z : W) : text z∈ThreeSAT.language ↔ Tandem.test z := by
  rw [text,ThreeSAT.encode_mem_language_iff,and_iff_right (show (board z).Is3CNF from typed z _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  refine ⟨fun ⟨_,h⟩ => forces ((check ..).mp h),fun u => ?_⟩
  obtain ⟨_,h,_⟩ := extends_from (trivial_part z (readKey 0)) u
  exact ⟨_,(check ..).mpr h⟩
theorem decoded (z : W) : Scope.source (text z)=board z := Scope.decoded_input (typed z _)
theorem verified (h : ThreeSAT.Witness (text z) w) : ok z (Assignment.get w) := by
  have e := ((Scope.ticket _ _).mp h).2
  rwa [decoded,check] at e

end
end KnotRoundTrip.Next.AnyTicket
