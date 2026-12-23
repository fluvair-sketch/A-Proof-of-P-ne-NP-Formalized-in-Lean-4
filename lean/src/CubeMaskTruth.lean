import CubeMaskFP

/-! The SAT variables range over the work-address word. The mask also
selects the ordered work/output types, so distinctness is automatic.
All heads, times and stored symbols are left to the original rule. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.SAT Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Shore.Pick (stream satisfies)
open scoped Classical
noncomputable section
variable {D : TMDesc} {Q : D.toTM.Q → Prop} {w t : ℕ} {x : W}

def enabled (w : ℕ) (x : W) (a : Addr) :=
  out (a 0)=false ∧ out (a 1)=true ∧
    satisfies (stream x) x.length (Nat.toBits w (number (a 0)))

theorem address0 (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    Coast.Table.atBit (query D w t m a v) (5*w) = out (a 0) := by
  rw [Coast.Table.atBit,format,List.append_assoc,List.getElem?_append_right
    (by rw [head_size]),head_size,Nat.sub_self,List.append_assoc,wired]
  rfl

theorem address1 (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    Coast.Table.atBit (query D w t m a v) (Wire.offset w) = out (a 1) := by
  rw [Coast.Table.atBit,Wire.field,wired]
  rfl

theorem vars (size : x.length<w) (large : D.w<w) :
    Groups.legal (width w) (guard D Q w x) := by
  intro i h
  simp only [guard,fire,BoolFormula.vars,Finset.mem_union,Finset.mem_singleton] at h
  rcases h with a|rfl|rfl|a
  · exact legal large _ _ a
  · unfold width;omega
  · unfold width Wire.offset;omega
  exact valid size _ a

theorem evaluated (Q : D.toTM.Q → Prop) (size : x.length<w) (large : D.w<w)
    (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (guard D Q w x).eval (Coast.Table.atBit (query D w t m a v))=true ↔
      Q m.state ∧ ¬ enabled w x a := by
  rw [guard,BoolFormula.eval,Bool.and_eq_true,actual large]
  apply and_congr Iff.rfl
  rw [BoolFormula.eval,Bool.not_eq_true',← Bool.not_eq_true]
  apply not_congr
  simp only [fire,BoolFormula.eval,address0,address1,Bool.and_eq_true,
    Bool.not_eq_true',eval_form _ _ _ size,enabled]

theorem output {P : Packet} (Q : P.D.toTM.Q → Prop)
    (size : x.length<P.w) (large : P.D.w<P.w) :
    (raw P.D Q P.w x).WellFormed (width P.w) ∧
      realizes P (raw P.D Q P.w x) Q (enabled P.w x) := by
  obtain ⟨wf,_,read⟩ := Raw.render _ _ (by unfold width;omega) (vars (Q:=Q) size large)
  refine ⟨wf,fun t m a v => ?_⟩
  change Binary.observe ((guard P.D Q P.w x).compileRaw (width P.w))
    (query P.D P.w t m a v)=true ↔ _
  rw [read _ (Coast.Native.fixed ..)]
  exact evaluated Q size large m a v

def rate (D : TMDesc) (Q : D.toTM.Q → Prop) := ctrlCost D (fixed D Q)+100
def limit (D : TMDesc) (Q : D.toTM.Q → Prop) := 11*(rate D Q)^2+1

theorem bill {n : ℕ} (time : w=2*n+3) (enough : limit D Q≤n)
    (size : x.length≤n) (wf : (raw D Q w x).WellFormed (width w)) :
    (raw D Q w x).encode.length≤n^3 := by
  have low : 0<n := by unfold limit at enough;omega
  have rateBound : 11*(rate D Q)^2≤n := by unfold limit at enough;omega
  have base := fee D w (fixed D Q)
  have k : ctrlCost D (fixed D Q)≤ctrlCost D (fixed D Q)*n := Nat.le_mul_of_pos_right _ low
  apply Wide.invoice low (show 0<rate D Q by unfold rate;omega) rateBound _ _ wf
  · simp only [raw,BoolFormula.length_compileRaw,guard,control,fire,form,
      BoolFormula.size,Shore.Pick.length,rate,Nat.add_mul]
    omega
  rw [width,rate,Nat.add_mul]
  omega

end
end KnotRoundTrip.Next.Saturation.Mask
