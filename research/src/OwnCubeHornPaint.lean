import OwnCubeHornPaintBits

/-! Three prescribed values on the original full-width queries.
The same two positions serve all eight patterns. The gate count is
at most five and every absolute parent reference is charged in the
ordinary serialized RawCircuit bound. -/
namespace CoastlineQ.Own.Cube.HornPaint
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width)
open Quant
open scoped Classical
noncomputable section

theorem fee {n w : ℕ} {C : RawCircuit} (clock : w=2*n+3)
    (ok : C.WellFormed (width w)) (count : C.length≤5) :
    C.encode.length≤140*n+351 := by
  have upper : C.encode.length≤Table.price (width w) C.length :=
    RawCircuit.encode_length_le _ _ C rfl ok.2
  apply le_trans (upper.trans (Table.mono count))
  rw [clock,Table.price,width]
  omega

theorem cubic {n : ℕ} (big : 13≤n) : 140*n+351≤n^3 := by
  have sq := Nat.mul_le_mul_right n (Nat.pow_le_pow_left big 2)
  rw [show n^3=n^2*n by ring]
  omega

theorem two_bits (P : Packet) {n : ℕ} (clock : P.w=2*n+3)
    {x y z : Bits} (hx : x.length=width P.w) (hy : y.length=width P.w) (hz : z.length=width P.w)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ∃ i<width P.w, ∃ j<width P.w, i≠j ∧
      (key i j x≠key i j y ∧ key i j x≠key i j z ∧ key i j y≠key i j z) ∧
      ∀ a b c : Bool, ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length≤5 ∧
        C.encode.length≤140*n+351 ∧
        Binary.observe C x=a ∧ Binary.observe C y=b ∧ Binary.observe C z=c ∧
        ∀ v : Bits, v.length=width P.w →
          Binary.observe C v=value (key i j x) (key i j y) (key i j z) a b c (key i j v) := by
  obtain ⟨i,hi,j,hj,ne,l,m,r⟩ := coordinates hx hy hz xy xz yz
  refine ⟨i,hi,j,hj,ne,⟨l,m,r⟩,fun a b c => ?_⟩
  let f := plan i j (key i j x) (key i j y) (key i j z) a b c
  have tiny : Tiny i j f := tiny_plan _ _ _ _ _ _ _ _
  have shape : Groups.legal (width P.w) f := by
    intro k mem
    rcases tiny.2 k mem with e|e
    · exact e.trans_lt hi
    exact e.trans_lt hj
  obtain ⟨ok,len,read⟩ := Raw.render (width P.w) f (by unfold width;omega) shape
  have small := len.trans_le tiny.1
  have test (v : Bits) (hv : v.length=width P.w) :
      Binary.observe (f.compileRaw (width P.w)) v=
        value (key i j x) (key i j y) (key i j z) a b c (key i j v) :=
    (read _ hv).trans (plan_eval _ _ _ _ _ _ _ _ _)
  obtain ⟨s,t,u⟩ := pattern l m r a b c
  exact ⟨_,ok,small,fee clock ok small,(test _ hx).trans s,(test _ hy).trans t,(test _ hz).trans u,test⟩

theorem paint_five (P : Packet) {n : ℕ} (clock : P.w=2*n+3) (big : 13≤n)
    {x y z : Bits} (hx : x.length=width P.w) (hy : y.length=width P.w) (hz : z.length=width P.w)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (a b c : Bool) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length≤5 ∧ C.encode.length≤n^3 ∧
      Binary.observe C x=a ∧ Binary.observe C y=b ∧ Binary.observe C z=c := by
  obtain ⟨_,_,_,_,_,_,all⟩ := two_bits P clock hx hy hz xy xz yz
  obtain ⟨C,ok,count,price,l,m,r,_⟩ := all a b c
  exact ⟨C,ok,count,price.trans (cubic big),l,m,r⟩

theorem paint (P : Packet) {n : ℕ} (clock : P.w=2*n+3) (big : 16≤n)
    {x y z : Bits} (hx : x.length=width P.w) (hy : y.length=width P.w) (hz : z.length=width P.w)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (a b c : Bool) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.encode.length≤n^3 ∧
      Binary.observe C x=a ∧ Binary.observe C y=b ∧ Binary.observe C z=c := by
  obtain ⟨C,ok,_,paid,letters⟩ := paint_five P clock (by omega) hx hy hz xy xz yz a b c
  exact ⟨C,ok,paid,letters⟩

end
end CoastlineQ.Own.Cube.HornPaint
#print axioms CoastlineQ.Own.Cube.HornPaint.two_bits
#print axioms CoastlineQ.Own.Cube.HornPaint.paint_five
#print axioms CoastlineQ.Own.Cube.HornPaint.paint
