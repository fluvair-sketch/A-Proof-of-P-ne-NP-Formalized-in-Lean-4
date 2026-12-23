import OwnCompile
import QuantPrune

/-! Conjunction charged only for the suffix. The gate count in the
existential Splice.combine does not identify its prefix, so keep the
prefix explicitly by tracking each old wire with NativeJoin.push. -/
namespace CoastlineQ.Own.Cube.Charge
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Bits width query)
open Quant
open NativeJoin (pin from_pool push cap)
noncomputable section

def extra (w g d : ℕ) := (d+1)*(2*(w+g+d+1)+8)

variable {w : ℕ} {C D : RawCircuit}

private theorem snoc (C : RawCircuit) (g : RawGate) :
    (C++[g]).TopologicallyWellFormed w ↔
      C.TopologicallyWellFormed w ∧ g.WellFormedAt (w+C.length) := by
  rw [RawCircuit.topologicallyWellFormed_append_internal,RawCircuit.topologicallyWellFormed_cons]
  exact and_congr_right fun _ => and_iff_left (fun i => Fin.elim0 i)

private theorem retain (ok : (C++D).TopologicallyWellFormed w)
    {i : ℕ} (lt : i < w+C.length) (x : Bits) (len : x.length=w) :
    pin (C++D) i x = pin C i x := by
  subst w
  obtain ⟨s,h,u⟩ := from_pool ((RawCircuit.topologicallyWellFormed_append_internal ..).mp ok).1 lt
  obtain ⟨z,e,_⟩ := from_pool ok (i:=i) (by rw [List.length_append]; omega)
  have tail := e
  rw [RawCircuit.evalAux?_append_internal,h] at tail
  change RawCircuit.evalAux? D s = some z at tail
  have hit := (RawCircuit.evalAux?_preserves_prefix_internal tail
    (Array.getElem?_eq_some_iff.mp u).choose).trans u
  calc
    _ = z[i]?.getD false := by rw [pin,e]; rfl
    _ = _ := by rw [hit]; rfl

private theorem last (ok : C.TopologicallyWellFormed w) {g : RawGate}
    (valid : g.WellFormedAt (w+C.length)) (x : Bits) (len : x.length=w) :
    pin (C++[g]) (w+C.length) x = g.eval (pin C g.input₀ x) (pin C g.input₁ x) := by
  subst w
  obtain ⟨s,run,bit⟩ := (push g.op g.negated₀ g.negated₁
    (from_pool ok valid.1) (from_pool ok valid.2)).2
  simp [pin,run,bit]

private theorem place (base : C.TopologicallyWellFormed w) (D : RawCircuit)
    (right : D.TopologicallyWellFormed w) :
    ∃ E : RawCircuit, E.length=D.length ∧ (C++E).TopologicallyWellFormed w ∧
      ∀ i < w+D.length, ∃ j < w+(C++E).length,
        ∀ x : Bits, x.length=w → pin (C++E) j x = pin D i x := by
  induction D using List.reverseRecOn with
  | nil =>
    refine ⟨[],rfl,by simpa,fun i hi => ?_⟩
    simp only [List.length_nil,Nat.add_zero] at hi
    refine ⟨i,by rw [List.append_nil]; omega,fun x len => ?_⟩
    rw [List.append_nil]
    exact retain (C:=[]) (D:=C) base hi x len
  | append_singleton D g ih =>
    obtain ⟨src,vg⟩ := (snoc D g).mp right
    obtain ⟨E,size,dst,wire⟩ := ih src
    obtain ⟨a,ha,left⟩ := wire _ vg.1
    obtain ⟨b,hb,rightBit⟩ := wire _ vg.2
    let h : RawGate := ⟨g.op,a,b,g.negated₀,g.negated₁⟩
    have vh : h.WellFormedAt (w+(C++E).length) := ⟨ha,hb⟩
    have ok := (snoc _ _).mpr ⟨dst,vh⟩
    refine ⟨E++[h],by simp [size],?_⟩
    rw [←List.append_assoc]
    refine ⟨ok,fun i hi => ?_⟩
    simp only [List.length_append,List.length_singleton] at hi
    by_cases endWire : i=w+D.length
    · subst i
      refine ⟨w+(C++E).length,by simp only [List.length_append,List.length_singleton]; omega,
        fun x len => ?_⟩
      rw [last dst vh x len,last src vg x len]
      change g.eval (pin (C++E) a x) (pin (C++E) b x)=_
      rw [left x len,rightBit x len]
    obtain ⟨j,hj,same⟩ := wire i (by omega)
    refine ⟨j,by rw [List.length_append];omega,fun x len => ?_⟩
    rw [retain ok hj x len,retain right (i:=i) (by omega) x len,same x len]

private theorem result (wf : C.WellFormed w) (x : Bits) (len : x.length=w) :
    pin C (w+C.length-1) x = Binary.observe C x := by
  subst w
  rw [Binary.observe,RawCircuit.eval?,ite_eq_right (by simpa using wf.1)]
  rfl

/-- The right argument adds exactly its own gates and a final AND. -/
theorem suffix (left : C.WellFormed w) (right : D.WellFormed w) :
    ∃ S : RawCircuit, S.length=D.length+1 ∧ (C++S).WellFormed w ∧
      ∀ x : Bits, x.length=w →
        Binary.observe (C++S) x = (Binary.observe C x && Binary.observe D x) := by
  obtain ⟨E,size,ok,wire⟩ := place left.2 D right.2
  have a : w+C.length-1 < w+C.length := by have := List.length_pos_iff.mpr left.1; omega
  have b : w+D.length-1 < w+D.length := by have := List.length_pos_iff.mpr right.1; omega
  obtain ⟨j,hj,same⟩ := wire _ b
  have hi : w+C.length-1 < w+(C++E).length := by rw [List.length_append]; omega
  refine ⟨E++[cap (w+C.length-1) j],by simp [size],?_⟩
  rw [←List.append_assoc]
  refine ⟨⟨by simp,(snoc _ _).mpr ⟨ok,⟨hi,hj⟩⟩⟩,fun x len => ?_⟩
  apply (NativeJoin.value _ _ _ x).trans
  rw [retain ok a x len,same x len,result left x len,result right x len]

private theorem price {S : RawCircuit} {g d : ℕ}
    (ok : (C++S).TopologicallyWellFormed w) (small : C.length≤g) (size : S.length=d+1) :
    (RawCircuit.encode (C++S)).length ≤ C.encode.length + extra w g d := by
  have separate : (RawCircuit.encode (C++S)).length+1 = C.encode.length+S.encode.length := by
    simp only [RawCircuit.length_encode,List.length_append,List.map_append,List.sum_append]
    omega
  have cost := RawCircuit.encode_length_le _ _ S size
    ((RawCircuit.topologicallyWellFormed_append_internal ..).mp ok).2
  have bound := Nat.mul_le_mul_left (d+1)
    (show 2*(w+C.length+(d+1))+5 ≤ 2*(w+g+d+1)+7 by omega)
  rw [extra,Nat.mul_succ (d+1) (2*(w+g+d+1)+7)]
  omega

theorem add {P : Quant.Packet} {C D : RawCircuit}
    (left : C.WellFormed (width P.w)) (right : D.WellFormed (width P.w)) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧
      G.encode.length ≤ C.encode.length + extra (width P.w) (Nat.sqrt (2*C.encode.length)) D.length ∧
      inv P G = NativeJoin.meet (inv P C) (inv P D) := by
  obtain ⟨F,wf,paid,sq,eq⟩ := Prune.shrink_paid left
  obtain ⟨S,size,ok,same⟩ := suffix wf right
  refine ⟨F++S,ok,(price ok.2 (Nat.le_sqrt.mpr sq) size).trans (Nat.add_le_add_right paid _),?_⟩
  funext t m a v
  have l := Coast.Native.fixed (raw:=P.D) (w:=P.w) (t:=t) m a v
  have read := same (query P.D P.w t m a v) l
  simp only [Binary.observe,eq _ l] at read
  exact read

end
end CoastlineQ.Own.Cube.Charge
#print axioms CoastlineQ.Own.Cube.Charge.suffix
#print axioms CoastlineQ.Own.Cube.Charge.add
