import OwnMenuWord
import OwnSweepMath

/-! The extra label declares when the rewind reaches cell zero,
the largest requested head position, and the selected state. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native (Bits Addr Ink Meta)
open Quant.Tickets (two)
noncomputable section

def label (Z H q : ℕ) (y : Bits) :=
  pair (Tag.pack Z) (pair (Tag.pack H) (pair (Tag.pack q) y))

def bundle (p : Bits) := pairSnd (pairSnd (Menu.extra p))
def inputField (p : Bits) := pairFst (pairSnd (pairSnd (pairSnd p)))

def addr : Addr := two (.work 0) (.out 0)
def ink : Ink := fun _ => Γ.start

def metaAt {j : ℕ} (A : TM j) (q : (machine A).toTM.Q) (h : ℕ) : Meta (machine A).toTM.Q :=
  ⟨q,Park.origin A,h,1⟩

def R (z : Bits) :=
  let p := pairFst z
  let r := pairSnd z
  let u := bundle p
  Nat.fromBits (pairFst r) + Nat.fromBits (pairSnd r) = Nat.fromBits (pairFst u) ∧
    Nat.fromBits (pairSnd r) ≤ Nat.fromBits (pairFst (pairSnd u))

def F (z : Bits) : Bits :=
  let p := pairFst z
  let r := pairSnd z
  let w := 2*p.length+3
  Nat.toBits w (Nat.fromBits (pairFst r)) ++
    Nat.toBits w (Nat.fromBits (pairFst (pairSnd (pairSnd (bundle p))))) ++
    Nat.toBits w (Nat.fromBits (inputField p)) ++
    Nat.toBits w (Nat.fromBits (pairSnd r)) ++ Nat.toBits w 1 ++
    ((false :: Nat.toBits w 0) ++ (true :: Nat.toBits w 0)) ++ [true,true,true,true]

end
end CoastlineQ.Own.Sweep
