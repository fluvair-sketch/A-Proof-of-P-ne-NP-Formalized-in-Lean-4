import OwnRom
import OwnSlots

/-! The local lookup key retains the five low words, the complete
state label, both tape tags and the two ordered old symbols. -/
namespace CoastlineQ.Own.Keys
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
noncomputable section

def key (D : TMDesc) (w b : ℕ) (x : Bus.Reading D w) : Bits :=
  Nat.toBits b x.t ++ Nat.toBits (D.w+1) x.m.state.val ++
  Nat.toBits b x.m.workHead ++ Nat.toBits b x.m.outHead ++
  keepAddressBits b (x.a 0) ++ keepAddressBits b (x.a 1) ++
  initialValueBits (x.v 0) ++ initialValueBits (x.v 1)

def arity (D : TMDesc) (b : ℕ) := 5*b+D.w+7

theorem key_length (D : TMDesc) (w b : ℕ) (x : Bus.Reading D w) :
    (key D w b x).length = arity D b := by
  simp only [key,arity,List.length_append,Nat.length_toBits,address_size,val_size]
  omega

end
end CoastlineQ.Own.Keys
#print axioms CoastlineQ.Own.Keys.key_length
