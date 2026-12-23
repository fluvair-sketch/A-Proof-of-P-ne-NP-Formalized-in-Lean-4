import OwnNative

/-! Finite control invariants used on the actual decoded compiler.
No time, work, or input history has been abstracted into a graph node.
All transition conditions are pointwise on the original TM table. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native (Meta Writable Addr Ink)
open scoped Classical
noncomputable section

structure Zones (M : TM 1) where
  valid : M.Q → Prop
  marked : M.Q → Prop
  hot : M.Q → Prop
  yes : M.Q
  readHi : M.Q
  readLo : M.Q

structure Law (M : TM 1) (Z : Zones M) : Prop where
  liveHi : Z.readHi≠M.qhalt
  liveLo : Z.readLo≠M.qhalt
  distinct : Z.readHi≠Z.readLo
  positive : Z.hot Z.yes
  quietHi : ¬Z.hot Z.readHi
  quietLo : ¬Z.hot Z.readLo
  step : ∀ q i w o, Z.valid q → q≠M.qhalt →
    let a := M.δ q i (fun _ => w) o
    Z.valid a.1 ∧
    (Z.marked a.1 → o=Γ.start ∧ a.2.2.2.2.2=Dir3.right) ∧
    (a.1=M.qhalt → Z.marked q ∧ (a.2.2.1.toΓ=Γ.one → q=Z.yes)) ∧
    (Z.hot a.1 → Z.hot q ∨ q=Z.readLo ∧ w=Γ.zero) ∧
    (a.1=Z.readLo → q=Z.readHi ∧ w=Γ.one ∧ a.2.2.2.2.1 0=Dir3.right) ∧
    (q=Z.readHi → (a.2.1 0).toΓ=w ∨ w=Γ.start)

def Entry {M : TM 1} (Z : Zones M) (q : M.Q) :=
  Z.valid q ∧ ¬Z.marked q ∧ ¬Z.hot q ∧ q≠Z.readLo ∧ q≠M.qhalt

end
end CoastlineQ.Own
