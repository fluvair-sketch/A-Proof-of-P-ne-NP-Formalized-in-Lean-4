import FibreRoute
import FibreBox
import FibreTruncate

/-! Uniqueness without excluding positive witnesses. Every
nonempty fibre other than the specified marked slot contracts.
The exceptional slot needs a separate nontriviality proof. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

theorem contracts (e : d≠peak) (v : (full z d).Nonempty) : ContractibleSpace ↥(full z d) := by
  obtain ⟨F,t,h⟩ := route (z:=z) e
  obtain ⟨p,u⟩ := v
  let k : ↥(full z d) := ⟨p,u⟩
  let m : ↥(full z d) := ⟨F k,t.end_at.2 k⟩
  apply Seam.contracts (a:=m)
  apply t.trans
  exact ⟨fun x => line (F x.2) (F k) x.1,
    Flags.line_c (t.end_at.1.comp continuous_snd) continuous_const continuous_fst,
    fun x => plane (A:=settled z d) (B:=ok z d) (fun _ g => g.1.1)
      (convex e (h _) (h k) _),
    fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
theorem regular (e : d≠peak) (v : (region z d).Nonempty) :
    ContractibleSpace ↥(region z d) :=
  (ordinary z d).contractibleSpace_iff.mp
    (contracts e (v.mono fun _ h => inside_region h))

def exceptional (z : Bits) (d : Slot) :=
  (region z d).Nonempty ∧ ¬ContractibleSpace ↥(region z d)
theorem unique (z : Bits) : ∀ d, exceptional z d → d=peak :=
  fun _ q => Classical.byContradiction (fun e => q.2 (regular e q.1))

theorem active (g : Overall.clean z) : (region z peak).Nonempty ↔ Tandem.test z := by
  rw [exists_iff]
  change observes z false true true true false false true ↔ _
  rw [factor,Gate.highest g,Gate.point g];simp
theorem nothing (k : ¬Tandem.test z) (g : Overall.clean z) :
    ¬∃ d, exceptional z d := by
  rintro ⟨d,v⟩
  have q := unique z d v
  subst d
  exact k ((active g).mp v.1)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
