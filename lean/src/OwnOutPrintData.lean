import OwnParkPrint

/-! The two output guards apply independently at each old slot,
including when both slots name the same output cell. -/
namespace CoastlineQ.Own.OutPrint
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native

def condition {Q : Type} (ok : Q → Prop) (seen : Q → Γ → Prop) (r : ℕ) (g : Γ)
    (m : Meta Q) (a : Addr) (v : Ink) :=
  ok m.state ∧
  (∀ i, a i = Writable.out m.outHead → seen m.state (v i)) ∧
  (∀ i, a i = Writable.out r → v i = g)

end CoastlineQ.Own.OutPrint
