import ForkSpell

/-! A genuine KEEP whose two targets are exactly the read heads,
and its genuine FORBID, exclude the joint pattern 11. All time
and address fields stay in the original codec. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}
variable {R : Paint} {w o : Γ} {b : Bool} {i : Key}

def complete (P : Packet) (C : RawCircuit) :=
  ∀ z∈CoastlineQ.Quant.rows P, clears P.D P.w P.d P.cfg P.state C z
def yes (P : Packet) (F : Verdict.Rule P.D.toTM) (C : RawCircuit) (i : Key) (b : Bool) :=
  (C.eval? (address P F i b)).getD false=true

theorem fits (neg : Negative P.D P.w P.d P.cfg) (F : Verdict.Rule P.D.toTM)
    (a : active P i) (b : Bool) :
    NativeFits P.w i.time (head F i) (targets (head F i) b) := by
  have e : 1<2^P.w := Nat.one_lt_two_pow
    (show P.w≠0 by have := neg.stateFits;omega)
  obtain ⟨_,_,h⟩ := neg.space
  obtain ⟨t,x,y⟩ := a
  refine bound (m:=head F i) ⟨by omega,x,y,e,?_⟩ rfl b
  intro j
  fin_cases j
  · exact Nat.le_sub_one_of_lt y
  exact Nat.le_sub_one_of_lt e

def payload (i : Key) := CoastlineQ.Quant.Tickets.symbols i.out i.work i.out

theorem clash (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (codec : Stop.Codec P) (q : complete P C) (a : active P i) :
    yes P F C i false → ¬yes P F C i true := by
  intro l u
  let m := head F i
  let x := targets m true
  let v := olds (payload i) true
  have ok : Staged.active P i.time m x v :=
    ⟨a.1,au.1,Pivot.distinct _ _,Pivot.coherent (m:=m) rfl _ _⟩
  have old : prior (Pivot.bit P C) i.time m x v=true :=
    (Pivot.paired (m:=m) (v:=payload i) rfl true).mpr ⟨l,u⟩
  have b := fits neg F a true
  obtain ⟨z,r,d⟩ := prints codec b v
  have h := q z r
  rw [clears,testTrialBits_valid _ _ _ _ _ _ _ _ d,Stop.transition P] at h
  have result := h ok old
  have finish : (Staged.after P m v).state=P.D.toTM.qhalt :=
    (au.2 (P.cfg.input.cells m.inputHead) i.work i.out).1
  have w : dangerB x (Staged.contents P m x v)=true := by
    refine (dangerB_correct _ _).mpr ⟨0,rfl,?_⟩
    change nextCell P.D.toTM P.cfg.input.cells m i.work i.out (.out 1) i.out=Γ.one
    rw [nextCell,ite_eq_left (show m.outHead≠0 ∧ 1=m.outHead from ⟨show (1:ℕ)≠0 by decide,rfl⟩)]
    exact (au.2 _ _ _).2
  let G := fun y => (C.eval? y).getD false
  have ctl : ∀ z∈CoastlineQ.Quant.rows P, Coast.Native.check P.D P.w P.d P.cfg P.state G z=true :=
    fun z r => q z r
  exact (by decide : true≠false) (w.symm.trans
    (Stop.terminal codec G ctl (t:=i.time+1) (m:=Staged.after P m v) (a:=x)
      (v:=Staged.contents P m x v) a.1 finish ok.2.2.1 b.2.2.2.2 result))

end
end KnotRoundTrip.Next.Shore.Fork
