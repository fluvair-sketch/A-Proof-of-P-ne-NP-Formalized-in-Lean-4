import CubeMaskCompare

/-! The head data and the two address words are those of the old
four-field challenge. Nothing is guessed about their values. -/
namespace KnotRoundTrip.Next.Saturation.Mask
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Coast.Table (atBit)
open scoped Classical
noncomputable section
variable {w t n i j : ℕ} {D : TMDesc} {u : W}

theorem slice (a b c : W) (eq : u=a++b++c) (start : j=a.length) (k : i<b.length) :
    atBit u (j+i)=atBit b i := by
  rw [atBit,atBit,eq,start,List.append_assoc,List.getElem?_append_right
    (Nat.le_add_right ..),Nat.add_sub_cancel_left,List.getElem?_append_left k]

theorem work (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (l : i<w) :
    atBit (query D w t m a v) (3*w+i)=atBit (Nat.toBits w m.workHead) i := by
  apply slice (Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead) _
    (Nat.toBits w m.outHead ++ (keepAddressBits w (a 0) ++ keepAddressBits w (a 1)) ++
      (initialValueBits (v 0) ++ initialValueBits (v 1)))
  · simp only [format,typedInvHeader,List.append_assoc]
  · simp only [List.length_append,Nat.length_toBits];omega
  rwa [Nat.length_toBits]

theorem outputHead (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (l : i<w) :
    atBit (query D w t m a v) (4*w+i)=atBit (Nat.toBits w m.outHead) i := by
  apply slice (Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead ++
    Nat.toBits w m.workHead) _
    ((keepAddressBits w (a 0) ++ keepAddressBits w (a 1)) ++
      (initialValueBits (v 0) ++ initialValueBits (v 1)))
  · simp only [format,typedInvHeader,List.append_assoc]
  · simp only [List.length_append,Nat.length_toBits];omega
  rwa [Nat.length_toBits]

theorem firstAddr (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (l : i<w) :
    atBit (query D w t m a v) (5*w+1+i)=atBit (Nat.toBits w (number (a 0))) i :=
  by rw [show 5*w+1+i=5*w+i+1 by omega];exact literal m a v l

theorem lastAddr (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (l : i<w) :
    atBit (query D w t m a v) (Wire.offset w+1+i)=atBit (Nat.toBits w (number (a 1))) i := by
  apply slice (typedInvHeader D w t m ++ keepAddressBits w (a 0) ++ [out (a 1)]) _
    (initialValueBits (v 0) ++ initialValueBits (v 1))
  · rw [format,wired (a 1)]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · rw [List.length_append,List.length_append,head_size,address_size,Wire.offset];rfl
  rwa [Nat.length_toBits]

def lock (w : ℕ) :=
  BoolFormula.conj (eqBits (3*w) (5*w+1) w) (eqBits (4*w) (Wire.offset w+1) w)

theorem loc {a : Writable} (h : addressAtMost (2^w-1) a) : number a<2^w := by
  have z := Nat.two_pow_pos w
  cases a <;> simp only [number,addressAtMost] at * <;> omega

theorem locked (m : Meta D.toTM.Q) (a : Addr) (v : Ink) (fit : NativeFits w t m a) :
    (lock w).eval (atBit (query D w t m a v))=true ↔
      m.workHead=number (a 0) ∧ m.outHead=number (a 1) := by
  rw [lock,BoolFormula.eval,Bool.and_eq_true,eval_many,eval_many]
  apply and_congr
  · constructor
    · intro same
      exact bits (fun k low =>
        (work m a v low).symm.trans ((same k low).trans (firstAddr m a v low)))
        fit.2.2.1 (loc (fit.2.2.2.2 0))
    intro eq k l
    rw [work m a v l,firstAddr m a v l,eq]
  constructor
  · intro same
    exact bits (fun k low =>
      (outputHead m a v low).symm.trans ((same k low).trans (lastAddr m a v low)))
      fit.2.2.2.1 (loc (fit.2.2.2.2 1))
  intro eq k l
  rw [outputHead m a v l,lastAddr m a v l,eq]

end
end KnotRoundTrip.Next.Saturation.Mask
