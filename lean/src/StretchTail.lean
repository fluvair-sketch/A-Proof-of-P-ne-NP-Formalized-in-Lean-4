import StretchCharge

/-! If the source machine halts on this one short word, the REAL
post-preparation run is bounded by the tail cost, even if the
initial scan takes longer than the entire putative short proof.
There is no assumption of uniform correctness in this lemma. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open Complexity.CircuitCode
open Coast.Native (Bits Negative within)
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant
open Verdict (pack rule cutoff probe)
variable {D : TM k} {P : Packet} {pad L : ℕ} {i : Key P.D.toTM} {C : RawCircuit}

open PNPBlueprint.FixedAlternation.NativeSafety (uniformShortClock_fits compactPacketRadius
  fixedNativeRadius_heads uniformShortClockWidth)
open Coast.Native (metaAtMost viewMeta)
variable {t : ℕ} {c : Cfg k D.Q}

def tail (k n t : ℕ) := 1+nativePackedTailCost n n k t

theorem after_prep (u : D.reachesIn t (D.initCfg (page D pad)) c) (stop : D.halted c) :
    let P := pack D pad
    ∃ H≤tail k (page D pad).length t, ∃ f,
      P.D.toTM.reachesIn H P.cfg f ∧ P.D.toTM.halted f ∧
        (f.output.cells 1=Γ.one ↔ c.output.cells 1=Γ.one) := by
  let M := nativePackedCompilerTM D
  let d := M.descOfTM
  let x := encodeDesc d++suffix pad
  let n := (page D pad).length
  let b := nativePackedPrepCost (encodeDesc d).length x.length x.length.bits.length
  obtain ⟨T,l,f,p,h,bit,_⟩ := nativePackedCompiler_run D d (suffix pad) u stop
  have front : M.reachesIn b (M.initCfg x) (nativeCompilerCheckpoint D d (suffix pad)) :=
    nativeCompiler_checkpoint_exact _ _ _
  have all : M.reachesIn T (M.initCfg x) f := p
  have s := M.reachesIn_le_halt front all h
  obtain ⟨q,initial,late⟩ := reachesIn_prefix_internal all s
  have eq := TM.reachesIn_right_unique front initial
  rw [←eq] at late
  have upper : T≤b+1+nativePackedTailCost x.length.bits.length n k t := l
  have len : x.length.bits.length≤n := by
    have e : n=2*(encodeDesc d).length+2+x.length.bits.length := pair_length _ _
    rw [e];omega
  refine ⟨T-b,?_,M.descCfg f,M.descOfTM_reachesIn late,(M.descOfTM_halted f).mpr h,bit⟩
  change T-b≤tail k n t
  unfold tail
  unfold nativePackedTailCost at upper ⊢
  omega

theorem fields (D : TM k) (pad : ℕ) :
    let P := pack D pad
    P.D.w<P.w ∧ ∃ b, metaAtMost b (viewMeta P.cfg) ∧ b+P.d<2^P.w := by
  let R := fixedNativeDesc D
  let x := encodeDesc R
  let b := compactPacketRadius 2 x (total D pad)
  have h : (fixedNativeDesc D).w<Shore.span D pad := Nat.lt_of_succ_le (le_max_left _ _)
  exact ⟨h,b,fixedNativeRadius_heads D 2 (suffix pad),
    (uniformShortClock_fits R.w 2 x (total D pad)).1⟩
theorem contains {n : ℕ} (v : 1≤n) (K : ℕ) : extent K n≤2^(2*n+2) := by
  have h : rise K n≤2^n := Nat.pow_le_pow_right (by decide) (Nat.div_le_self n K)
  have r : n<2^n := Nat.lt_two_pow_self
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2)
    (show n+3≤2*n+2 by omega))
  rw [extent,Nat.pow_add]
  omega

end
end KnotRoundTrip.Next.Shore.Stretch
