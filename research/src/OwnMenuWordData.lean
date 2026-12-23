import OwnLabel

/-! Keep both existing labels, then add a timestamp and a state mask.
At the FP interface the requested state number is the length of the
second component. The two slot orders permute symbols with addresses. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (leftPad)
open KnotRoundTrip.Next.Coast.Native (Bits Addr Ink Meta Writable)
open Quant.Tickets (two)
noncomputable section

variable {j : ℕ}

def payload (A : TM j) (D s : ℕ) (mask y : Bits) :=
  Tag.payload A D (pair (Tag.pack s) (pair mask y))

def extra (p : Bits) := pairSnd (Tag.strip (Tag.strip (pairSnd p)))

def U (p : Bits) : Bits := pairFst (pairSnd (extra p))

def addr (j : ℕ) (dir : Bool) : Addr :=
  if dir then two (.out 1) (.work (verdictAddr j))
  else two (.work (verdictAddr j)) (.out 1)

def ink (p : Bits) (dir : Bool) : Ink :=
  let out := Γ.ofBool (p[0]?.getD false)
  if dir then two out Γ.zero else two Γ.zero out

def metaAt (A : TM j) (q : (machine A).toTM.Q) : Meta (machine A).toTM.Q :=
  ⟨q,Park.origin A,verdictAddr j,1⟩

def ordered (dir : Bool) (a b : Bits) := if dir then b++a else a++b

def render (dir : Bool) (p : Bits) (i : ℕ) : Bits :=
  let w := 2*p.length+3
  let start := Tag.strip (pairSnd p)
  let inp := leftPad w (pairFst (pairSnd (pairSnd start)))
  let work := leftPad w (pairFst (pairSnd (pairSnd (pairSnd start))))
  let one := leftPad w [true]
  leftPad w (pairFst (extra p)) ++ Nat.toBits w i ++ inp ++ work ++ one ++
    ordered dir (false::work) (true::one) ++
    ordered dir [false,false] [false,p[0]?.getD false]

def F (dir : Bool) (z : Bits) := render dir (pairFst z) (pairSnd z).length

end
end CoastlineQ.Own.Menu
