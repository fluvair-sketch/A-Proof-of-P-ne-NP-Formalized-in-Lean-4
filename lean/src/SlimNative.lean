import SlimStart

/-! Unconditional diagonalization for a uniform two-writable-tape
reader at the native checkpoint. The selected entire short word
is fixed before the execution time, output bit or trace is known. -/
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
variable {M : TM 1} {z y : Bits}

def transfers (M : TM 1) (z : Bits) (H : ℕ) (b : Bool) :=
  ∃ c, M.reachesIn H (openAt M z) c ∧ M.halted c ∧
    (b=true ↔ c.output.cells 1=Γ.one)

theorem replay {b : Bool} (h : transfers M z H b) :
    transfers (enter M).descOfTM.toTM z (1+1+H) b := by
  obtain ⟨c,v,q,k⟩ := h
  let A := enter M
  have head : A.descCfg (openAt A z) = openAt A.descOfTM.toTM z := by
    unfold openAt
    exact congrArg (fun s => Cfg.mk s (line (pairFst z)) (fun _ : Fin 1 => line (pairSnd z))
      (line z)) (Verdict.initial A)
  have r := A.descOfTM_reachesIn (hand v)
  rw [head] at r
  exact ⟨_,r,(A.descOfTM_halted _).mpr ((phase2Wrap_halted_iff wait M _).mpr q),k⟩

theorem virtual (D : TMDesc) : openAt D.toTM (Coast.Native.short D)=checkpoint D := by
  rw [openAt,Coast.Native.short,pairFst_pair,pairSnd_pair];rfl

def responds (M : TM 1) (z : Bits) (H : ℕ) :=
  transfers M z H (decide (z∈Q))
def decides (M : TM 1) (T : ℕ → ℕ) :=
  ∀ z, ∃ H≤T z.length, responds M z H

theorem opposing (M : TM 1) (n : ℕ) :
    ∃ z∈dom, n≤z.length ∧
      ∀ H b, transfers M z H b → budget z.length (1+1+H)≤z.length^3 →
        (z∈Q ↔ b≠true) := by
  let X := (enter M).descOfTM
  obtain ⟨D,g,e,q,l⟩ := many (compile_park _ (parked M)) (max n (2^X.w))
  obtain ⟨a,b⟩ := max_le_iff.mp l
  have fit : D.w<depth (N D) := by
    have s : (enter M).descOfTM.w<(N D).size := Nat.lt_size.mpr b
    rw [q]; unfold depth; omega
  refine ⟨Coast.Native.short D,valid_packet _,a,fun H y p cost => ?_⟩
  have t : transfers D.toTM (Coast.Native.short D) (1+1+H) y := by
    rw [e];exact replay p
  obtain ⟨f,run,halt,v⟩ := t
  rw [virtual] at run
  exact (reverse g run halt fit cost).trans (not_congr v.symm)

theorem one_scale (M : TM 1) (n : ℕ) :
    ∃ z∈dom, n≤z.length ∧ ∀ H, responds M z H →
      z.length^3<200000000*(z.length.size+1)^2*(z.length+(1+1+H)+1)^2 := by
  obtain ⟨z,p,v,h⟩ := opposing M n
  refine ⟨z,p,v,fun H g => lt_of_not_ge ?_⟩
  intro u
  have f := h _ _ g u
  simp only [decide_eq_true_eq,ne_eq] at f
  exact iff_not_self f

end
end KnotRoundTrip.Next.Shore.Slim
