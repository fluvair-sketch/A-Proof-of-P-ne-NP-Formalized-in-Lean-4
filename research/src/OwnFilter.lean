import OwnControl

/-! The strong mode also blocks the two-bit verdict 10. Its extra
premise will be stated as one ordered old pair at the high-bit read.
The marker check is defined on both tapes, including aliases. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native (Meta Writable Addr Ink)
open scoped Classical
noncomputable section

def index : Writable → ℕ
  | .work n => n
  | .out n => n

def authentic (a : Addr) (v : Ink) :=
  ∀ i : Fin 2, v i=Γ.start ↔ index (a i)=0

def Hold {M : TM 1} (Z : Zones M) (strong : Bool)
    (m : Meta M.Q) (a : Addr) (v : Ink) :=
  Z.valid m.state ∧ (Z.marked m.state → m.outHead=1) ∧ authentic a v ∧
  (strong=true → ¬Z.hot m.state ∧
    (m.state=Z.readLo → ∀ i : Fin 2, a i=Writable.work m.workHead → v i≠Γ.zero))

end
end CoastlineQ.Own
