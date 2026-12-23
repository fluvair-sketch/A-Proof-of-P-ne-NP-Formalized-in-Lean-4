import QuantDelay
import QuantEarlyTrace
import QuantEarlyPrint

/-! Uniform in the description and in H. The control schedule and
intervals are compiled into the actual native circuit using the
unchanged w-bit fields. There is no witness for an uncharged lookup. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width)
open scoped Classical
noncomputable section

theorem bounded (P : Packet) (h : Native.Negative P.D P.w P.d P.cfg)
    (H : ℕ) (cap : H≤P.d) :
    ∃ E : RawCircuit, stable P H E ∧ E.length≤512*(H+1)*(P.w+1) ∧
      E.encode.length≤Table.price (width P.w) (512*(H+1)*(P.w+1)) := by
  obtain ⟨ctrl,ink,U,spans,small,calendar,init,out,one,heads,step,halt⟩ := trace P h H cap
  obtain ⟨B,_,space⟩ := h.space
  have actual : Segment P H U ctrl ink :=
    ⟨small,by omega,init,out,one,heads,step,halt⟩
  obtain ⟨G,w,k,e⟩ := render (D:=P.D) h.stateFits small calendar
  let C := G.compileRaw (width P.w)
  obtain ⟨wf,l,val⟩ := Raw.render _ G (by unfold width;omega : 0<width P.w) w
  have fee : C.encode.length≤Table.price (width P.w) C.length :=
    RawCircuit.encode_length_le _ _ _ rfl wf.2
  refine ⟨C,correct actual wf ?_,l.trans_le k,fee.trans (Table.mono (l.trans_le k))⟩
  intro t m a v valid
  let x := Native.query P.D P.w t m a v
  have len : x.length=width P.w := Native.fixed _ _ _
  change value id (Raw.labels (width P.w) C) x=true ↔ _
  rw [Raw.observe len,val x len]
  exact e _ _ _ _ valid

theorem prefix_guard {P : Packet} {H n : ℕ} (neg : Native.Negative P.D P.w P.d P.cfg)
    (clk : P.w=2*n+3) (big : 4≤n) (room : Delay.cost P.D*(H+1)^2≤n) :
    ∃ E : RawCircuit, stable P (min H P.d) E ∧ E.length≤Delay.purse P.D n ∧
      Side.multiplier P.D*E.encode.length≤n^3 := by
  obtain ⟨E,a,g,fee⟩ := bounded P neg (min H P.d) (min_le_right _ _)
  obtain ⟨low,upper⟩ := Delay.interval clk big room
  exact ⟨E,a,g.trans upper,(Nat.mul_le_mul_left _ fee).trans (Delay.threshold (P:=P) low (by omega))⟩

/-- One prefix works for ALL actions and ALL competing programs
simultaneously. Its dependence on the packet and time cap precedes
the universal choice of a short competing circuit. -/
theorem late_failure {P : Packet} {H n : ℕ} {k : QuantOrigin.Key P.D.toTM} {s : Bool}
    (codec : Stop.Codec P) (neg : Native.Negative P.D P.w P.d P.cfg)
    (clk : P.w=2*n+3) (big : 4≤n) (room : Delay.cost P.D*(H+1)^2≤n)
    (high : Side.expensive P n k s)
    {C : RawCircuit} (wf : C.WellFormed (width P.w))
    (ind : Stop.inductiveOn P id (Raw.labels (width P.w) C))
    (price : 2*Delay.factor P.D*C.encode.length≤n^3) :
    ∃ z y j m, H≤j ∧ Canonical.frame P k s C z j m ∧
      Canonical.acceptsOld P k s j m C ∧ Canonical.incompatible P k s j m z y ∧
      ¬(Canonical.tests P C z ∧ Canonical.tests P C y) := by
  obtain ⟨E,shield,cap,_⟩ := prefix_guard neg clk big room
  exact Delay.delay codec high shield cap (Delay.interval clk big room).1 wf ind price

end
end CoastlineQ.Quant.Early
#print axioms CoastlineQ.Quant.Early.bounded
#print axioms CoastlineQ.Quant.Early.prefix_guard
#print axioms CoastlineQ.Quant.Early.late_failure
