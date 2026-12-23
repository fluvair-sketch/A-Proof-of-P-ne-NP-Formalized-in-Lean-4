import OraclePrinter

/-! Rewind and scan the output, charging for the delimiters.
The presence of arbitrary data after the first blank does not
change the query. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open Relative (W fast)
open scoped Classical
noncomputable section

abbrev Rest (n : ℕ) := Tape × (Fin n → Tape)
variable {n : ℕ} (M : TM n) (A : BooleanOracle)

def spareNext (b : Rest n) : Rest n :=
  (b.1.move .right,fun i => (b.2 i).writeAndMove Γ.blank .right)
def stage (M : TM n) (s : Phase M.Q) (q o : Tape) (b : Rest n) : OracleCfg n (printer M).Q :=
  ⟨s,b.1,q,b.2,o⟩

theorem saves {q : Tape} (h : q.StartInvariant) : q.write (keep q.read).toΓ=q := by
  by_cases k : q.head=0
  · rw [Tape.write,ite_eq_left k]
  have m := h.read_ne_start (show 1≤q.head by omega)
  have a : (keep q.read).toΓ=q.read := by
    cases e : q.read <;> simp_all only [keep,Γw.toΓ,ne_eq,not_true_eq_false]
  rw [Tape.write,ite_eq_right k,a]
  change { q with cells:=Function.update q.cells q.head (q.cells q.head)}=q
  rw [Function.update_eq_self]

theorem later {q o : Tape} {s t : Phase M.Q} {d : Dir3}
    (a : s≠Phase.done) (b : branch s=none) (c : q.StartInvariant) (f : free o)
    (k : ∀ x w, instruction M s x q.read w o.read=advanceEnd M t q.read o.read d)
    (v : Rest n) :
    (printer M).step A (stage M s q o v)=
      some (stage M t (q.move (if q.read=Γ.start then .right else d)) bank (spareNext v)) := by
  simp only [OracleTM.step,stage,printer,ite_eq_right a,b,k,advanceEnd,Tape.writeAndMove,
    saves c,spareNext,show Γw.blank.toΓ=Γ.blank from rfl]
  rw [show (o.write Γ.blank).move (safe o.read)=bank from wait o f]

def delivered (M : TM n) (A : BooleanOracle) (q : OracleCfg n (printer M).Q) (m : ℕ) (d : Bool) :=
  ∃ r, (printer M).reachesIn A m q r ∧ (printer M).halted r ∧ r.output.cells 1=Γ.ofBool d

theorem precede {x y : OracleCfg n (printer M).Q} {m : ℕ} {d : Bool}
    (p : (printer M).step A x=some y) (q : delivered M A y m d) :
    delivered M A x (m+1) d := by
  obtain ⟨r,h,t⟩ := q
  exact ⟨r,.step p h,t⟩

theorem output (b : Bool) (q : Tape) (v : Rest n) :
    delivered M A (stage M (.send b) q bank v) 1 b := by
  let r := stage M .done
    (q.writeAndMove (keep q.read).toΓ (if q.read=Γ.start then .right else .right))
    (bank.writeAndMove (Γw.ofBool b).toΓ (safe bank.read)) (spareNext v)
  have h : (printer M).step A (stage M (.send b) q bank v)=some r := by rfl
  refine ⟨r,.step h .zero,rfl,?_⟩
  change ((bank.write (Γw.ofBool b).toΓ).move (safe bank.read)).cells 1=Γ.ofBool b
  rw [Tape.move_cells,Tape.write,ite_eq_right (by decide : bank.head≠0)]
  change Function.update bank.cells 1 (Γw.ofBool b).toΓ 1=_
  rw [Function.update_self,Γw.ofBool_toΓ]

theorem lookup (q : Tape) (v : Rest n) :
    delivered M A (stage M .ask q bank v) 2 (A q.oracleQuery) := by
  refine precede M A ?_ (output M A (A q.oracleQuery) q v)
  have ne : (stage M .ask q bank v).state≠(printer M).qhalt := by intro e;cases e
  cases e : A q.oracleQuery
  · exact OracleTM.step_query_false ne rfl e
  exact OracleTM.step_query_true ne rfl e

theorem query {q : Tape} {u : W} (out : q.HasOutput u) (atEnd : q.head=u.length+1) :
    q.oracleQuery=u := by
  apply List.ext_getElem (by rw [Tape.length_oracleQuery,atEnd,Nat.add_sub_cancel])
  intro i h k
  simp only [Tape.oracleQuery,List.getElem_ofFn,out.1 i k]
  cases u[i] <;> rfl

end
end KnotRoundTrip.Next.OracleControl
