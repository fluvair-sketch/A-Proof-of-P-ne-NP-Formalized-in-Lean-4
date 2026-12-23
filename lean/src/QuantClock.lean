import QuantSeal

/-! If the real computation halts by the protected horizon, no
assumption about later rows is necessary. Reject later times using
a comparison in the actual one-output raw circuit. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width)
open scoped Classical
noncomputable section

variable {P : Packet} {T N : ℕ}
def stopFormula (w T : ℕ) (G : BoolFormula) :=
  BoolFormula.conj (Words.cmp false 0 (Nat.toBits w T)) G

theorem cut_time (T : ℕ) (p : T<2^P.w) (G : BoolFormula) (t : ℕ) (l : t<2^P.w)
    (m : Native.Meta P.D.toTM.Q) (a : Native.Addr) (v : Native.Ink) :
    let x := Native.query P.D P.w t m a v
    (stopFormula P.w T G).eval (Table.atBit x)=true ↔ t≤T ∧ G.eval (Table.atBit x)=true := by
  intro x
  have head (s : Bits) :
      (Words.cmp false 0 (Nat.toBits P.w T)).eval (Table.atBit (Nat.toBits P.w t++s))=true ↔
        t≤T := by
    simpa only [List.length_nil,List.nil_append,Nat.fromBits_toBits p,Nat.fromBits_toBits l,
      Bool.false_eq_true,ite_false] using
      Words.eval false [] (Nat.toBits P.w t) (Nat.toBits P.w T) s (by simp [Nat.length_toBits])
  rw [stopFormula,BoolFormula.eval,Bool.and_eq_true]
  apply and_congr_left
  intro _
  simp only [x,Native.format,Native.typedInvHeader,List.append_assoc]
  exact head _

theorem actual_price (neg : Native.Negative P.D P.w P.d P.cfg) {f : Cfg 1 P.D.toTM.Q}
    (path : P.D.toTM.reachesIn T P.cfg f) (halt : P.D.toTM.halted f) (cap : T≤P.d) :
    Raw.whole P (Table.price (width P.w) (516*(T+1)*(P.w+1))) := by
  obtain ⟨ctrl,ink,U,spans,small,cal,init,out,one,heads,step,final⟩ := trace P neg T cap
  obtain ⟨B,_,space⟩ := neg.space
  have tick : P.d<2^P.w := by omega
  have actual : Segment P T U ctrl ink :=
    ⟨small,tick,init,out,one,heads,step,final⟩
  obtain ⟨G,w,k,ev⟩ := render (D:=P.D) neg.stateFits small cal
  let A := Native.applyAt P.D P.w (fun x => G.eval (Table.atBit x))
  have read : Reads P T U ctrl ink A := ev
  let Q := stopFormula P.w T G
  have shape : Groups.legal (width P.w) Q := by
    intro i h
    simp only [Q,stopFormula,BoolFormula.vars,Finset.mem_union] at h
    rcases h with e|e
    · have u := Words.shape e
      rw [Nat.length_toBits] at u
      unfold width;omega
    · exact w i e
  have cost : Q.size≤516*(T+1)*(P.w+1) := by
    have c := Words.cost false 0 (Nat.toBits P.w T)
    rw [Nat.length_toBits] at c
    rw [show Q.size = (Words.cmp false 0 (Nat.toBits P.w T)).size+G.size+1 by
      unfold Q stopFormula;rw [BoolFormula.size]]
    nlinarith
  let C := Q.compileRaw (width P.w)
  obtain ⟨wf,size,val⟩ := Raw.render _ Q (by unfold width;omega : 0<width P.w) shape
  have fee : C.encode.length≤Table.price (width P.w) C.length :=
    RawCircuit.encode_length_le _ _ _ rfl wf.2
  refine ⟨C,wf,fee.trans (Table.mono (size.trans_le cost)),?_⟩
  apply sealed actual read (stop actual path halt)
  intro t l m a v
  let x := Native.query P.D P.w t m a v
  change Binary.observe C x=true ↔ t≤T ∧ G.eval (Table.atBit x)=true
  rw [val _ (Native.fixed _ _ _)]
  exact cut_time (P:=P) T small.fits G _ (l.trans_lt tick) m a v

theorem fee (clock : P.w=2*N+3) (big : 4≤N) (cheap : 5120000*(T+1)^2≤N) :
    Table.price (width P.w) (516*(T+1)*(P.w+1))≤N^3 := by
  let W := width P.w
  let m := 516*(T+1)*(P.w+1)
  have hi : W+2≤22*N := by unfold W width;omega
  have upper : m≤1548*N*(T+1) := by
    change 516*(T+1)*(P.w+1)≤_
    rw [show 1548*N*(T+1)=516*(T+1)*(3*N) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hor : W+m+2≤1600*N*(T+1) := by
    have e := Nat.le_mul_of_pos_right (22*N) (by omega : 0<T+1)
    nlinarith
  calc
    Table.price W m ≤ 2*(W+m+2)^2 := by unfold Table.price;nlinarith
    _ ≤ 2*(1600*N*(T+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hor _)
    _ = N^2*(5120000*(T+1)^2) := by ring
    _ ≤ N^2*N := Nat.mul_le_mul_left _ cheap
    _ = N^3 := by ring

theorem short_run (neg : Native.Negative P.D P.w P.d P.cfg) {f : Cfg 1 P.D.toTM.Q}
    (path : P.D.toTM.reachesIn T P.cfg f) (halt : P.D.toTM.halted f) (cap : T≤P.d)
    (clock : P.w=2*N+3) (big : 4≤N) (cheap : 5120000*(T+1)^2≤N) :
    Binary.works P N := by
  obtain ⟨C,w,l,g⟩ := actual_price neg path halt cap
  exact ⟨C,⟨w,l.trans (fee clock big cheap)⟩,g⟩

theorem long_run (neg : Native.Negative P.D P.w P.d P.cfg) {f : Cfg 1 P.D.toTM.Q}
    (path : P.D.toTM.reachesIn T P.cfg f) (halt : P.D.toTM.halted f) (cap : T≤P.d)
    (clock : P.w=2*N+3) (big : 4≤N) (no : ¬Binary.works P N) :
    N<5120000*(T+1)^2 :=
  lt_of_not_ge fun cheap => no (short_run neg path halt cap clock big cheap)

end
end CoastlineQ.Quant.Early
#print axioms CoastlineQ.Quant.Early.actual_price
#print axioms CoastlineQ.Quant.Early.short_run
#print axioms CoastlineQ.Quant.Early.long_run
