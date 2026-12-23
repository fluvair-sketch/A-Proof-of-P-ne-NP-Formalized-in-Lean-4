import OwnPark

/-! Preservation of the short packet on the physical output tape,
including consistency of any deferred output read. -/
namespace CoastlineQ.Own.OutControl
open Complexity Complexity.TM

structure Colors (M : TM 1) where
  ok : M.Q → Prop
  seen : M.Q → Γ → Prop

def Law (M : TM 1) (F : Colors M) : Prop :=
  ∀ q i w o, q≠M.qhalt → F.ok q → F.seen q o →
    let a := M.δ q i (fun _ => w) o
    a.1≠M.qhalt → F.ok a.1 ∧ (a.2.2.1.toΓ = o ∨ o=Γ.start) ∧
      ∀ y : Γ, (a.2.2.2.2.2=Dir3.stay → y = o) → F.seen a.1 y

end CoastlineQ.Own.OutControl
