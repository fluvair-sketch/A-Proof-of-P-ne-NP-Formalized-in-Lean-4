import SlimPrice
import StretchDiagonal

/-! For the ORIGINAL cubic budget. On every legal parked
description whose short counter fits the bound, the actual Q bit
is the opposite of the physical output. The hypothesis names the
specific checkpoint and the number of ticks after it. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc fixedNativeRadius_heads)
def literal (D : TMDesc) : Packet :=
  ⟨D,wires D,deadline D,checkpoint D,nativeTrialDecodeState D⟩

theorem reverse {f : Cfg 1 D.toTM.Q} (s : Starts D)
    (run : D.toTM.reachesIn H (checkpoint D) f)
    (done : D.toTM.halted f) (fit : D.w<depth (N D)) (cost : budget (N D) H≤(N D)^3) :
    Coast.Native.short D∈Q ↔ f.output.cells 1≠Γ.one := by
  have m := inside cost
  have t : H≤deadline D := clock m
  constructor
  · intro v e
    exact exclude s run t done e v
  intro no
  have n : Negative D (wires D) (deadline D) (checkpoint D) :=
    ⟨state_fits D,⟨N D+1, heads_fit D,time_fits D⟩,H,f,run,done,no⟩
  obtain ⟨C,a,c⟩ := proved (P:=literal D) rfl fit (heads_fit D) n run done t m
  exact (Shore.faithful s).mpr ⟨C,c.trans cost,fun r _ => a.2 _⟩

def agreed (D : TMDesc) (f : Cfg 1 D.toTM.Q) := Coast.Native.short D∈Q ↔ f.output.cells 1=Γ.one
theorem strict {f : Cfg 1 D.toTM.Q} (s : Starts D)
    (run : D.toTM.reachesIn H (checkpoint D) f)
    (done : D.toTM.halted f) (fit : D.w<depth (N D)) (truth : agreed D f) :
    (N D)^3<budget (N D) H := by
  by_contra! cost
  have v := reverse s run done fit cost
  exact iff_not_self (truth.symm.trans v)

variable {A : TM j} {pad : ℕ}
theorem radius (A : TM j) (pad : ℕ) :
    metaAtMost ((page A pad).length+1)
      (viewMeta (rawCompilerCheckpoint A (suffix pad))) := by
  let X := fixedNativeDesc A
  have e := (Coast.Native.original_width (total:=total A pad) X.w (Coast.Native.room X)).1
  have b : metaAtMost (Coast.Native.radius (encodeDesc X) (total A pad))
      (viewMeta (rawCompilerCheckpoint A (suffix pad))) := fixedNativeRadius_heads A 2 (suffix pad)
  rw [e] at b
  exact b

theorem native (h : real A pad) {f : Cfg 1 (fixedNativeDesc A).toTM.Q}
    (run : (fixedNativeDesc A).toTM.reachesIn H (rawCompilerCheckpoint A (suffix pad)) f)
    (done : (fixedNativeDesc A).toTM.halted f)
    (fit : (fixedNativeDesc A).w<depth (page A pad).length) :
    (page A pad).length^3<budget (page A pad).length H := by
  by_contra! cost
  have m := inside cost
  have t : H≤(Verdict.pack A pad).d := by rw [Stretch.span_exact];exact clock m
  obtain ⟨C,w,k⟩ := proved (P:=Verdict.pack A pad) (time_level _ _) fit (radius A pad)
    (negative h) run done t m
  exact Verdict.impossible h ⟨C,⟨w.1,k.trans cost⟩,fun _ _ => w.2 _⟩

end
end KnotRoundTrip.Next.Shore.Slim
