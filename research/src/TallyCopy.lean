import TallyRewind

/-! Reading a single input bit, making a query and appending its
answer takes three transitions, independently of the bit value.
A query word grows by one symbol after each read. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

structure Spells (t : Tape) (u : W) : Prop where
  valid : t.StartInvariant
  pos : 1≤t.head
  cells : ∀ i, ∀ h : i < u.length, t.cells (t.head+i)=Γ.ofBool (u[i]'h)
  last : t.cells (t.head+u.length)=Γ.blank

theorem Spells.next {t : Tape} {u : W} {c : Bool} (h : Spells t (c::u)) :
    t.read=Γ.ofBool c ∧ Spells (apply t burn) u := by
  have p := h.cells 0 (by simp)
  have e : t.read=Γ.ofBool c := by simpa [Tape.read] using p
  have f : (apply t burn).head=t.head+1 := by
    rw [burn,force (fun _ => rfl)]
    exact congrArg (·+1) (Tape.write_head _ _)
  have g (i) : (apply t burn).cells ((apply t burn).head+i)=t.cells (t.head+(i+1)) := by
    rw [f,burn,force (fun _ => rfl),Tape.writeAndMove,Tape.move_cells,Tape.write,
      ite_eq_right (by have := h.pos;omega : t.head≠0)]
    change Function.update t.cells t.head Γ.blank (t.head+1+i)=_
    rw [Function.update_of_ne (by omega),show t.head+1+i=t.head+(i+1) by omega]
  refine ⟨e,h.valid.writeAndMove _ _,by rw [f];omega,fun i v => ?_,?_⟩
  · rw [g,h.cells _ (by simp [v])];rfl
  rw [g];exact h.last

theorem putBit (b : Other r) (t : Tape) (n : ℕ) (v : W) {c : Bool} (h : t.read=Γ.ofBool c) :
    (machine P N).step A (copyAt P N .copy b t n v)=
      some (copyAt P N .ask (nextJ b) (apply t burn) n (v++[c])) := by
  have m : Γ.ofBool c≠Γ.blank := by cases c <;> decide
  have y : carry (Γ.ofBool c)=Γw.ofBool c := by cases c <;> rfl
  rw [copyAt,local_step P N A (by intro e;cases e) rfl]
  simp only [cmd,reads,copying,h,m,ite_false,y,mid,following,advance,append_bit,vacant,
    sendRight,parked (show reserve bank from .inr rfl)]
  rfl

theorem look (b : Other r) (t : Tape) (n : ℕ) (v : W) :
    (machine P N).step A (copyAt P N .ask b t n v)=
      some (copyAt P N (.got (A (ones n))) b t n v) := by
  rw [OracleTM.step,ite_eq_right (show (copyAt P N .ask b t n v).state≠(machine P N).qhalt
    from fun e => by cases e)]
  change some {copyAt P N .ask b t n v with
    state:=if A (tip (ones n)).oracleQuery then State.got true else State.got false}=_
  rw [query];cases A (ones n) <;> rfl

theorem putReply (b : Other r) (t : Tape) (n : ℕ) (v : W) {u : W} (p : Spells t u)
    (d : Bool) : (machine P N).step A (copyAt P N (.got d) b t n v)=
      some (copyAt P N .copy (nextJ b) t (n+1) (v++[d])) := by
  have h : apply t (preserve t.read .stay)=t :=
    move p.valid _ (fun e => (p.valid.read_ne_start p.pos e).elim)
  rw [copyAt,local_step P N A (by intro e;cases e) rfl]
  simp only [cmd,reads,got,mid,following,advance,next_one,h,append_bit,
    sendRight,parked (show reserve bank from .inr rfl)]
  rfl

def alternate (A : BooleanOracle) : ℕ → W → W
  | _,[] => []
  | n,c::w => c::A (ones n)::alternate A (n+1) w

theorem length_alt (n : ℕ) (w : W) : (alternate A n w).length=2*w.length := by
  induction w generalizing n with
  | nil => rfl
  | cons c w h => rw [alternate,List.length_cons,List.length_cons,h,List.length_cons];omega

theorem copy_run {u v : W} {t : Tape} {m : ℕ} {y : Cfg k N.Q} {n : ℕ}
    (p : Spells t u) (b : Other r)
    (l : N.reachesIn m (N.initCfg (v++alternate A n u)) y) (h : N.halted y) :
    done P N A (copyAt P N .copy b t n v) (m+v.length+5*u.length+3) (y.output.cells 1) := by
  induction u generalizing t v n b with
  | nil =>
    rw [alternate,List.append_nil] at l
    have e : t.read=Γ.blank := p.last
    rw [show m+v.length+5*([ ]:W).length+3=m+2+v.length+1 by simp;omega]
    exact last_copy P N A l h n b t e
  | cons c u ih =>
    obtain ⟨e,a⟩ := p.next
    let v' := v++[c]++[A (ones n)]
    have len : v'.length=v.length+2 := by simp [v']
    have eq : v++alternate A n (c::u)=v'++alternate A (n+1) u := by simp [alternate,v']
    rw [eq] at l
    have y := ih a (nextJ (nextJ b)) l
    have z := backstep P N A (putBit P N A b t n v e)
      (backstep P N A (look P N A _ _ _ _)
        (backstep P N A (putReply P N A _ _ _ _ a _) y))
    rw [len] at z
    rw [List.length_cons,show m+v.length+5*(u.length+1)+3=
      m+(v.length+2)+5*u.length+3+1+1+1 by omega]
    exact z

end
end KnotRoundTrip.Next.Tally
