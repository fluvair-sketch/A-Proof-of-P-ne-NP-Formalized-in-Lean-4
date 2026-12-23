import ListReuse

/-! Clearing a query takes exactly its length plus one steps after
the result is copied. Reuse is safe even after a long query followed
by an empty or much shorter one. -/
namespace KnotRoundTrip.Next.BatchRead
open Complexity Tally
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

def previousEnd (x : W) := (tip x).move .left

theorem step_left (x : W) : apply (tip x) back = previousEnd x := by
  have v : preserve (tip x).read .left=back := by rw [blank];rfl
  rw [←v]
  exact move (raw x _) .left (fun e => (ne_start x _ e).elim)

theorem last_value (x : W) (b : Bool) :
    previousEnd (x++[b])=(tip x).write (Γ.ofBool b) := by
  rw [previousEnd,←append_bit,force (fun _ => rfl),Γw.ofBool_toΓ]
  rfl

theorem erased (x : W) (b : Bool) : (previousEnd (x++[b])).read≠Γ.start ∧
    apply (previousEnd (x++[b])) back=previousEnd x := by
  rw [last_value]
  have h : (tip x).head≠0 := Nat.succ_ne_zero _
  have n : ((tip x).write (Γ.ofBool b)).read≠Γ.start := by
    rw [Tape.read,Tape.write_head,Tape.write,ite_eq_right h]
    change Function.update (tip x).cells (tip x).head (Γ.ofBool b) (tip x).head≠Γ.start
    rw [Function.update_self]
    cases b <;> decide
  have undo : ((tip x).write (Γ.ofBool b)).write Γ.blank=tip x := by
    have a : ((tip x).write (Γ.ofBool b)).head≠0 := by rw [Tape.write_head];exact h
    rw [Tape.write,ite_eq_right a,Tape.write_head,Tape.write,ite_eq_right h]
    have p : (tip x).cells (tip x).head=Γ.blank := blank x
    apply Tape.ext
    · rfl
    change Function.update (Function.update (tip x).cells (tip x).head (Γ.ofBool b))
      (tip x).head Γ.blank=(tip x).cells
    rw [Function.update_idem,←p,Function.update_eq_self]
  refine ⟨n,?_⟩
  rw [back,force (fun e => (n e).elim),Tape.writeAndMove,show Γw.blank.toΓ=Γ.blank from rfl,undo]
  rfl

theorem clear_step {u : W} {t : Tape} (p : Spells t u) (q : Tape) (b : Other r) (v : W) :
    (reader P N).step A (reading P N .erase b t q v)=
      some (reading P N (if q.read=Γ.start then .old .copy else .erase)
        (nextJ b) t (apply q back) v) := by
  have h : apply t (preserve t.read .stay)=t :=
    move p.valid _ (fun e => (p.valid.read_ne_start p.pos e).elim)
  rw [reading,localStep P N A (by intro e;cases e) rfl]
  simp only [command,reads,stage,act,advance,h,vacant,
    sendRight,parked (show reserve bank from .inr rfl)]
  rfl

theorem clear_run {u : W} {t : Tape} (p : Spells t u) (q : W) (b : Other r) (v : W)
    {m : ℕ} {d : Γ} (h : ∀ z, complete P N A (reading P N (.old .copy) z t bank v) m d) :
    complete P N A (reading P N .erase b t (previousEnd q) v) (m+1+q.length) d := by
  induction q using List.reverseRecOn generalizing b with
  | nil => exact previous P N A (clear_step P N A p _ _ _) (h (nextJ b))
  | append_singleton q a ih =>
    have g := clear_step P N A p (previousEnd (q++[a])) b v
    rw [ite_eq_right (erased _ _).1,(erased _ _).2] at g
    rw [List.length_append,List.length_singleton,←Nat.add_assoc]
    exact previous P N A g (ih _)

end
end KnotRoundTrip.Next.BatchRead
