import CubeWireErase
import CubeWireLength

/-! Read a real sign bit, not a side-channel flag. The input location
is determined by the public field width, code length and unary count.
The chosen polarity is that of the second physical address's tape. -/
namespace KnotRoundTrip.Next.Saturation.Wire
open Complexity Complexity.CircuitCode CoastlineQ
open Coast.Native
open scoped Classical
noncomputable section
variable {k w : ℕ} {C : RawCircuit} {x y : W} {b : Bool}

def suffix (w s : ℕ) := (s-1)+(s+w)+5
def place (w g n k : ℕ) :=
  n - (suffix w (g-2)+tail (g-2) 0 w k)+2

def lead (w : ℕ) (C : RawCircuit) :=
  NatCode.encode (C.length+1+w+1)++bytes (C++[seed])

theorem encoding (C : RawCircuit) (h : y.length=w) :
    (circuit w C y).encode=lead w C++bytes (chain (w+C.length) 0 y)++(finish w C y).encode := by
  rw [RawCircuit.encode,size,h]
  simp only [lead,bytes,circuit,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]

theorem cost (C : RawCircuit) (h : y.length=w) :
    (circuit w C y).encode.length=
      (lead w C).length+w*(w+C.length+0+w+4)+suffix w (w+C.length) := by
  rw [encoding C h,List.length_append,List.length_append,count,h,byte,finish,suffix]
  simp only [h]

theorem signal (C : RawCircuit) (h : y.length=w) (atK : y[k]?=some b) :
    let z := (circuit w C y).encode
    z[place w (digits z) z.length k]?=some (!b) := by
  have goal := pick (lead w C) (finish w C y).encode (w+C.length) 0 atK
  have fee : (finish w C y).encode.length=suffix w (w+C.length) := by
    rw [byte,finish,suffix]
    simp only [h]
  have gates : digits (circuit w C y).encode - 2 = w+C.length := by
    rw [header,size,h]
    omega
  dsimp only
  rw [place,gates,encoding C h]
  dsimp only at goal
  rwa [fee,h] at goal

def offset (w : ℕ) := 5*w+(w+1)
def duplicatePair : Addr := fun _ => .work 0

theorem field {Q : TMDesc} (w t : ℕ) (m : Meta Q.toTM.Q) (a : Addr) (v : Ink) :
    (query Q w t m a v)[offset w]?=(keepAddressBits w (a 1))[0]? := by
  have s : (typedInvHeader Q w t m ++ keepAddressBits w (a 0)).length = offset w :=
    by rw [List.length_append,head_size,address_size,offset]
  rw [format,←List.append_assoc (typedInvHeader Q w t m) (keepAddressBits w (a 0))
    (keepAddressBits w (a 1)),List.append_assoc _ (keepAddressBits w (a 1)),←s,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_append_left
      (by rw [address_size];omega : 0 < (keepAddressBits w (a 1)).length)]

variable (P : Quant.Packet)
def readIndex (w : ℕ) (z : W) := place (width w) (digits z) z.length (offset w)

theorem prices (C : RawCircuit) (a r : Addr) :
    (edited P C a).encode.length=(edited P C r).encode.length ∧
    readIndex P.w (edited P C a).encode=readIndex P.w (edited P C r).encode := by
  have u : (Wide.before P a).length=width P.w := fixed ..
  have v : (Wide.before P r).length=width P.w := fixed ..
  unfold edited
  have same := (cost C u).trans (cost C v).symm
  refine ⟨same,?_⟩
  rw [readIndex,readIndex,same,header,header,size,size,u,v]

theorem center_read (C : RawCircuit) :
    let z := (edited P C duplicatePair).encode
    z[readIndex P.w z]?=some true := by
  have k : (Wide.before P duplicatePair)[offset P.w]?=some false := field ..
  exact signal C (fixed ..) k

theorem altered_read (C : RawCircuit) (i : Wide.Index P.w) :
    let z := (edited P C (Wide.target i)).encode
    z[readIndex P.w z]?=some false := by
  have k : (Wide.before P (Wide.target i))[offset P.w]?=some true := field ..
  exact signal C (fixed ..) k

end
end KnotRoundTrip.Next.Saturation.Wire
