import OwnCubeMarkedWordBits
import OwnCompile

/-! A single marked word on the current clock slice and a fixed value
on the next slice. All other fields are read as serialized, including
any clipping. No decoding hypothesis on the marked word is needed. -/
namespace CoastlineQ.Own.Cube.MarkedWord
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width)
open Quant
open scoped Classical
noncomputable section

theorem take_time (P : Packet) (t : ℕ) (m : Native.Meta P.D.toTM.Q)
    (u : Native.Addr) (v : Native.Ink) :
    (Native.query P.D P.w t m u v).take P.w = Nat.toBits P.w t := by
  rw [Native.format]
  simp only [Native.typedInvHeader,List.append_assoc]
  exact List.take_left' (Nat.length_toBits ..)

theorem time_bit (P : Packet) {i : ℕ} (hi : i<P.w) (t : ℕ) (m : Native.Meta P.D.toTM.Q)
    (u : Native.Addr) (v : Native.Ink) :
    Table.atBit (Native.query P.D P.w t m u v) i = Table.atBit (Nat.toBits P.w t) i := by
  rw [Native.format]
  simp only [Native.typedInvHeader,List.append_assoc,Table.atBit]
  rw [List.getElem?_append_left (by rw [Nat.length_toBits];exact hi)]

theorem fee {n w : ℕ} {C : RawCircuit} (clock : w=2*n+3) (big : 4096≤n)
    (ok : C.WellFormed (width w)) (count : C.length≤37*n) :
    C.encode.length≤n^3 := by
  have upper : C.encode.length≤Table.price (width w) C.length :=
    RawCircuit.encode_length_le _ _ C rfl ok.2
  apply le_trans (upper.trans (Table.mono count))
  have cost : 2*(width w+37*n)+5≤105*n := by unfold width;omega
  have head : 37*n+1≤38*n^2 := by
    have sq := Nat.mul_le_mul_right n (show 1≤n by omega)
    rw [pow_two]
    omega
  calc
    Table.price (width w) (37*n) ≤ 38*n^2+37*n*(105*n) :=
      Nat.add_le_add head (Nat.mul_le_mul_left _ cost)
    _ = 3923*n^2 := by ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
    _ = n^3 := by ring

theorem paint_size (P : Packet) {n t : ℕ} {s : Bits}
    (clock : P.w=2*n+3) (big : 4096≤n) (time : t+1<2^P.w)
    (len : s.length=width P.w) (a b c : Bool) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length≤37*n ∧ C.encode.length≤n^3 ∧
      (∀ m u v, inv P C t m u v = if Native.query P.D P.w t m u v=s then b else a) ∧
      ∀ m u v, inv P C (t+1) m u v=c := by
  have diff : Nat.toBits P.w t ≠ Nat.toBits P.w (t+1) :=
    fun eq => Nat.ne_of_lt (Nat.lt_succ_self t) (Native.faithful (Nat.lt_of_succ_lt time) time eq)
  obtain ⟨i,hi,ne⟩ := Table.split_bit (w:=P.w)
    (by rw [Nat.length_toBits]) (by rw [Nat.length_toBits]) diff
  let old := Table.atBit (Nat.toBits P.w t) i
  let f := branch i old c (shade (mark P.w t s) a b)
  have shape : Groups.legal (width P.w) f := by
    apply branch_vars (show i<width P.w by unfold width;omega)
    apply shade_vars
    rw [← len]
    exact mark_vars _ _ _ (by rw [len];unfold width;omega)
  obtain ⟨wf,count,read⟩ := Raw.render _ _ (by unfold width;omega) shape
  have small : (f.compileRaw (width P.w)).length≤37*n := by
    rw [count]
    unfold f
    rw [branch_size]
    have k := shade_size (mark P.w t s) a b
    have h := mark_size P.w t s
    unfold width at len
    omega
  refine ⟨_,wf,small,fee clock big wf small,?_,?_⟩
  · intro m u v
    change Binary.observe _ (Native.query P.D P.w t m u v) = _
    rw [read _ (Native.fixed _ _ _)]
    unfold f
    rw [branch_read,time_bit P hi,ite_eq_left (show Table.atBit (Nat.toBits P.w t) i = old from rfl),
        shade_read]
    simp only [mark_read (take_time P t m u v) ((Native.fixed m u v).trans len.symm)]
  intro m u v
  change Binary.observe _ (Native.query P.D P.w (t+1) m u v) = _
  rw [read _ (Native.fixed _ _ _)]
  unfold f
  rw [branch_read,time_bit P hi,ite_eq_right ne.symm]

theorem paint (P : Packet) {n t : ℕ} {s : Bits}
    (clock : P.w=2*n+3) (big : 4096≤n) (time : t+1<2^P.w)
    (len : s.length=width P.w) (a b c : Bool) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.encode.length≤n^3 ∧
      (∀ m u v, inv P C t m u v = if Native.query P.D P.w t m u v=s then b else a) ∧
      ∀ m u v, inv P C (t+1) m u v=c := by
  obtain ⟨C,wf,_,paid,h⟩ := paint_size P clock big time len a b c
  exact ⟨C,wf,paid,h⟩

end
end CoastlineQ.Own.Cube.MarkedWord
#print axioms CoastlineQ.Own.Cube.MarkedWord.paint_size
#print axioms CoastlineQ.Own.Cube.MarkedWord.paint
