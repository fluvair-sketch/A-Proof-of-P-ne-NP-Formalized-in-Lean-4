import ListReset

/-! Operational semantics of the fixed two-bit instructions. -/
namespace KnotRoundTrip.Next.BatchRead
open Complexity Tally
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

theorem tag (s : Other r) (t : Tape) (q v : W) {b : Bool} (h : t.read=Γ.ofBool b) :
    (reader P N).step A (reading P N (.old .copy) s t (tip q) v)=
      some (reading P N (.token b) (nextJ s) (apply t burn) (tip q) v) := by
  have n : Γ.ofBool b≠Γ.blank := by cases b <;> decide
  have y : decide (Γ.ofBool b=Γ.one)=b := by cases b <;> rfl
  rw [reading,localStep P N A (by intro e;cases e) rfl]
  simp only [command,reads,h,n,ite_false,y,stage,act,advance,vacant,sendRight,
    parked (show reserve bank from .inr rfl)]
  rfl

theorem push (s : Other r) (t : Tape) (q v : W) {b : Bool} (h : t.read=Γ.ofBool b) :
    (reader P N).step A (reading P N (.token false) s t (tip q) v)=
      some (reading P N (.old .copy) (nextJ s) (apply t burn) (tip (q++[b])) v) := by
  have y : carry (Γ.ofBool b)=Γw.ofBool b := by cases b <;> rfl
  rw [reading,localStep P N A (by intro e;cases e) rfl]
  simp only [command,reads,h,y,stage,act,advance,vacant,sendRight,append_bit,
    parked (show reserve bank from .inr rfl)]
  rfl

theorem emit (s : Other r) (t : Tape) (q v : W) {b : Bool} (h : t.read=Γ.ofBool b) :
    (reader P N).step A (reading P N (.token true) s t (tip q) v)=
      some (reading P N (.old .ask) (nextJ s) (apply t burn) (tip q) (v++[b])) := by
  have y : carry (Γ.ofBool b)=Γw.ofBool b := by cases b <;> rfl
  rw [reading,localStep P N A (by intro e;cases e) rfl]
  simp only [command,reads,h,y,stage,act,advance,vacant,sendRight,append_bit,
    parked (show reserve bank from .inr rfl)]
  rfl

theorem ask (s : Other r) (t : Tape) (q v : W) :
    (reader P N).step A (reading P N (.old .ask) s t (tip q) v)=
      some (reading P N (.old (.got (A q))) s t (tip q) v) := by
  rw [OracleTM.step,ite_eq_right
    (show (reading P N (.old .ask) s t (tip q) v).state≠(reader P N).qhalt
      from fun e => by cases e)]
  change some {reading P N (.old .ask) s t (tip q) v with
    state:=if A (tip q).oracleQuery then Phase.old (.got true) else Phase.old (.got false)}=_
  rw [query];cases A q <;> rfl

theorem answer (s : Other r) {t : Tape} {u : W} (p : Spells t u) (q v : W) (d : Bool) :
    (reader P N).step A (reading P N (.old (.got d)) s t (tip q) v)=
      some (reading P N .erase (nextJ s) t (previousEnd q) (v++[d])) := by
  have h : apply t (preserve t.read .stay)=t :=
    move p.valid _ (fun e => (p.valid.read_ne_start p.pos e).elim)
  rw [reading,localStep P N A (by intro e;cases e) rfl]
  simp only [command,reads,stage,act,advance,h,sendRight,step_left,append_bit,
    parked (show reserve bank from .inr rfl)]
  rfl

theorem dispatch {u : W} {b : Bool} {q v : W} {m : ℕ} {d : Γ}
    (h : ∀ t, Spells t u → ∀ s,
      complete P N A (reading P N (.old .copy) s t bank (v++[b,A q])) m d) :
    ∀ t, Spells t (true::b::u) → ∀ s,
      complete P N A (reading P N (.old .copy) s t (tip q) v) (m+q.length+5) d := by
  intro t p s
  obtain ⟨r,x⟩ := p.next
  obtain ⟨l,y⟩ := x.next
  have endRun := clear_run P N A y q (nextJ (nextJ (nextJ s))) (v++[b]++[A q])
    (m:=m) (d:=d) (by rw [List.append_assoc];exact h _ y)
  have run := previous P N A (tag P N A s t q v r)
    (previous P N A (emit P N A (nextJ s) _ q v l)
      (previous P N A (ask P N A _ _ _ _)
        (previous P N A (answer P N A _ y _ _ _) endRun)))
  rw [show m+q.length+5=m+1+q.length+1+1+1+1 by omega];exact run

end
end KnotRoundTrip.Next.BatchRead
