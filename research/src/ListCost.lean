import ListScript
import OracleWindow

/-! One paid deterministic oracle machine for FP-generated batches
of queries followed by any ordinary P decision on the answers.
The bound is uniform even in the oracle. -/
namespace KnotRoundTrip.Next.BatchRead
open Complexity Tally
open scoped Classical
noncomputable section
open BarrierRoundTrip.Relative (fast)
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

theorem run_script {l : Plan} {m : ℕ} {y : Cfg k N.Q}
    (p : N.reachesIn m (N.initCfg (replies A l)) y) (h : N.halted y)
    {s : Flag P N} (j : winding P N s) (b : Other r) {t o : Tape}
    (u : reserve o) (v : t.StartInvariant) (q : t.HasOutput (script l)) :
    complete P N A (lifted P N (loader P N s b t o)) (m+cost l+4+t.head) (y.output.cells 1) := by
  generalize ref : t.head=i
  induction i generalizing t o s b with
  | zero =>
    have a : t.read=Γ.start := by rw [Tape.read,ref];exact v.1
    have step := back_one P N A j b t o u v
    rw [ite_eq_left a,safe,ite_eq_left a] at step
    have act := line P N A (v:=[]) l p h _ (at_marker v q ref) (nextJ b)
    exact previous P N A step act
  | succ i ih =>
    have a := v.read_ne_start (by omega : 1≤t.head)
    have step := back_one P N A j b t o u v
    rw [ite_eq_right a,safe,ite_eq_right a] at step
    have z := (Tape.hasOutput_congr (Tape.move_cells t .left) (script l)).mpr q
    exact previous P N A step (ih (.inl rfl) _ (.inr rfl) (v.move _) z
      (by simp [Tape.move,ref]))

theorem extend {x y : OracleCfg (count r k) (reader P N).Q} {m n : ℕ} {d : Γ}
    (p : (reader P N).reachesIn A m x y) (v : complete P N A y n d) :
    complete P N A x (n+m) d := by
  induction p with
  | zero => exact v
  | step r _ ih => exact previous _ _ _ r (ih v)

theorem initial (x : W) :
    (reader P N).initCfg x=lifted P N (loading P N (P.initCfg x) (Tape.init [])) := by
  have e : bundled (r:=r) (k:=k)
      ⟨fun _ => Tape.init [],Tape.init [],Tape.init [],fun _ => Tape.init []⟩=
        (fun _ => Tape.init []) := by
    funext i;unfold bundled;cases (atPort r k).symm i <;> rfl
  simp only [loading,place,lifted,e]

theorem timed {x : W} {l : Plan} {n m : ℕ} {c : Cfg r P.Q} {y : Cfg k N.Q}
    (p : P.reachesIn n (P.initCfg x) c) (stop : P.halted c)
    (out : c.output.HasOutput (script l))
    (h : N.reachesIn m (N.initCfg (replies A l)) y) (done : N.halted y) :
    ∃ t, t≤m+6*n+4 ∧ complete P N A ((reader P N).initCfg x) t (y.output.cells 1) := by
  have s : c.output.StartInvariant := ⟨TM.output_cells_zero_eq_start_of_reachesIn p rfl,
    TM.output_cells_ne_start_of_reachesIn p Tape.StartInvariant.init_nil.2⟩
  have moving : c.output.head≤0+n := P.output_head_reachesIn_bound p
  have len := TM.output_length_le_of_reachesIn p out
  have total := price l
  obtain ⟨q,z,b⟩ := before P N A p (o:=Tape.init []) (.inl rfl)
  have g := run_script P N A h done (s:=.load c.state) (.inr (congrArg State.load stop))
    (c.input,c.work) z s out
  rw [initial]
  exact ⟨m+cost l+4+c.output.head+n,by omega,extend P N A b g⟩

def issued (A : BooleanOracle) (f : W → Plan) (V : Language) :=
  {x : W | replies A (f x)∈V}

theorem combined {f : W → Plan} {V : Language} (h : (fun x => script (f x))∈FP) (p : V∈Complexity.P) :
    ∃ r d, ∃ M : OracleTM r, ∃ T : ℕ → ℕ, BigO T (· ^ (d:ℕ)) ∧
      ∀ A : BooleanOracle, M.DecidesInTime A (issued A f V) T := by
  obtain ⟨a,r,P1,t,k,g⟩ := h
  obtain ⟨b,s,P2,u,l,q⟩ := Set.mem_iUnion.mp p
  obtain ⟨d,_,bound⟩ := PNP.ClockBridge.shifted_clock q
  obtain ⟨c,_,pre⟩ := PNP.ClockBridge.shifted_clock g
  have cost1 : PolyBound t := ((PolyBound.id.add (PolyBound.const 2)).pow c).mono pre
  have time := ((cost1.add (PolyBound.const 2)).pow d).add ((PolyBound.const 6).mul cost1)
  obtain ⟨e,y⟩ := (time.add (PolyBound.const 4)).bigO
  refine ⟨count r s,e,reader P1 P2,_,y,fun A x => ?_⟩
  obtain ⟨a,n,h1,run1,o1,w1⟩ := k x
  obtain ⟨b,m,h2,run2,o2,yes,no⟩ := l (replies A (f x))
  obtain ⟨i,budget,z,H,r1,last⟩ := timed P1 P2 A run1 o1 w1 run2 o2
  have size := (length_reply A (f x)).2.trans (k.output_length_le x)
  have h3 : m≤(t x.length+2)^d :=
    h2.trans ((bound _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right size 2) _))
  exact ⟨z,i,budget.trans (Nat.add_le_add_right
    (Nat.add_le_add h3 (Nat.mul_le_mul_left 6 h1)) 4),H,r1,
    fun v => last.trans (yes v),fun v => last.trans (no v)⟩

theorem efficient {f : W → Plan} {V : Language} (h : (fun x => script (f x))∈FP) (p : V∈Complexity.P) :
    fast A (issued A f V) := by
  obtain ⟨_,_,_,_,b,q⟩ := combined h p
  exact ⟨_,_,_,_,b,q _⟩

end
end KnotRoundTrip.Next.BatchRead
