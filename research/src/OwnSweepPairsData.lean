import OwnSweepWord
import OwnSelectQuery

/-! Ordered old reads at the two fixed tape markers and the two
current head addresses. The alias test uses the full input number.
Only the actual query is serialized at the native width. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant.Tickets (Slot)
open scoped Classical
noncomputable section

def old (p : Bits) (g : Γ) : NativeJoin.Old
  | .inl _ => Γ.start
  | .inr false => g
  | .inr true => Γ.ofBool (p[0]?.getD false)

def location (h : ℕ) : Slot → Writable
  | .inl i => addr i
  | .inr false => .work h
  | .inr true => .out 1

def position (u : Bits) := Nat.fromBits (pairSnd (pairSnd u))
def fieldWidth (u : Bits) := 2*(pairFst u).length+3

def probe (g : Γ) (i k : Slot) (u : Bits) :=
  let w := fieldWidth u
  let l := location (position u)
  let a := old (pairFst u) g
  (F u).take (5*w) ++ (keepAddressBits w (l i) ++ keepAddressBits w (l k)) ++
    (initialValueBits (a i) ++ initialValueBits (a k))

def Bad (z : Bits) : Prop :=
  let c := pairFst z
  let u := pairSnd z
  R u ∧ ∀ g : Γ, (g = Γ.start ↔ position u = 0) →
    ∃ i k : Slot, location (position u) i ≠ location (position u) k ∧
      Select.absent c (probe g i k u)

def Broken {j : ℕ} (A : TM j) (q : (machine A).toTM.Q) (p : Bits) (t h : ℕ) (c : Bits) : Prop :=
  let m := metaAt A q h
  let l := extendAddr m addr
  ∀ g : Γ, (g = Γ.start ↔ h = 0) →
    ∃ i k : Slot, l i ≠ l k ∧
      Select.absent c (query (machine A) (2*p.length+3) t m
        (Quant.Tickets.two (l i) (l k)) (Quant.Tickets.two (old p g i) (old p g k)))

end
end CoastlineQ.Own.Sweep
