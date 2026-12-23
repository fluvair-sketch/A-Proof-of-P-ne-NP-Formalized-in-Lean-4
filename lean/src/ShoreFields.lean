import PNPBlueprint.SingleClockClosureCodeInvariant
import CoastPacket

/-! Identify the two local namespaces, so the independently
compiled row theorems can be used in the owner archive without
an assumed translation principle. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}

abbrev Bits := List Bool
def address : Writable → Coast.Native.Writable
  | .work i => .work i
  | .out i => .out i
def metadata {Q : Type} (m : Meta Q) : Coast.Native.Meta Q :=
  ⟨m.state,m.inputHead,m.workHead,m.outHead⟩
def moveTrial {Q : Type} : Trial 2 Q → Coast.Native.Trial 2 Q
  | .initial a => .initial (address ∘ a)
  | .closure t m a v => .closure t (metadata m) (address ∘ a) v
  | .forbid t m a v => .forbid t (metadata m) (address ∘ a) v

theorem injective : Function.Injective address := by
  intro a b h;cases a <;> cases b <;> simp [address] at h ⊢ <;> assumption
theorem cell {Q : Type} (c : Cfg 1 Q) (a : Writable) :
    viewCell c a=Coast.Native.viewCell c (address a) := by cases a <;> rfl
theorem update (tm : TM 1) (I : ℕ → Γ) (m : Meta tm.Q) (wr wo : Γ) (a : Writable) (g : Γ) :
    nextCell tm I m wr wo a g=Coast.Native.nextCell tm I (metadata m) wr wo (address a) g := by
  cases a <;> rfl
theorem old {Q : Type} (m : Meta Q) (a : Fin 2 → Writable) (i : Fin 2 ⊕ Bool) :
    address (extendAddr m a i) = Coast.Native.extendAddr (metadata m) (address ∘ a) i := by
  rcases i with _|b
  · rfl
  cases b <;> rfl

theorem distinct (a : Fin 2 → Writable) :
    distinctB a = Coast.Native.distinctB (address ∘ a) := by
  apply Bool.eq_iff_iff.mpr
  rw [distinctB_correct,Coast.Native.distinctB_correct]
  exact ⟨fun f => injective.comp f,fun f _ _ e => f (congrArg address e)⟩
theorem agrees {Q : Type} (m : Meta Q) (a : Fin 2 → Writable) (v : Fin 2 ⊕ Bool → Γ) :
    consistentB (extendAddr m a) v =
    Coast.Native.consistentB (Coast.Native.extendAddr (metadata m) (address ∘ a)) v := by
  apply Bool.eq_iff_iff.mpr
  rw [consistentB_correct,Coast.Native.consistentB_correct,Consistent,Coast.Native.Consistent]
  simp only [←old,injective.eq_iff]
theorem danger (a : Fin 2 → Writable) (v : Fin 2 → Γ) :
    dangerB a v=Coast.Native.dangerB (address ∘ a) v := by
  apply Bool.eq_iff_iff.mpr
  rw [dangerB_correct,Coast.Native.dangerB_correct]
  exact exists_congr fun i => and_congr_left fun _ => injective.eq_iff.symm

theorem value (D : TMDesc) (C : RawCircuit) (w t : ℕ) (m : Meta D.toTM.Q)
    (a : Fin 2 → Writable) (v : Fin 2 → Γ) :
    invariantOfCode D w C t m a v =
    Coast.Native.invariantOfCode D w C t (metadata m) (address ∘ a) v := by
  have u (i : Fin 2) : keepAddressBits w (a i) =
      Coast.Native.keepAddressBits w ((address ∘ a) i) := by
    rw [Function.comp_apply];cases a i <;> rfl
  have q : (fun i => keepAddressBits w (a i)) =
      (fun i => Coast.Native.keepAddressBits w ((address ∘ a) i)) := funext u
  rw [invariantOfCode,Coast.Native.invariantOfCode,keepTypedQuery,Coast.Native.keepTypedQuery,q]
  rfl
theorem keep (D : TMDesc) (C : RawCircuit) (w t : ℕ) (m : Meta D.toTM.Q)
    (a : Fin 2 → Writable) (v : Fin 2 ⊕ Bool → Γ) :
    testAllKeep (k:=2) (fun g =>
      if distinctB (fun i => extendAddr m a (g i)) then
        invariantOfCode D w C t m (fun i => extendAddr m a (g i)) (fun i => v (g i)) else true) =
    Coast.Native.testAllKeep (k:=2) (fun g =>
      if Coast.Native.distinctB (fun i => Coast.Native.extendAddr (metadata m) (address ∘ a) (g i)) then
        Coast.Native.invariantOfCode D w C t (metadata m)
          (fun i => Coast.Native.extendAddr (metadata m) (address ∘ a) (g i)) (fun i => v (g i)) else true) := by
  have eq : @testAllKeep 2 = @Coast.Native.testAllKeep 2 := rfl
  rw [eq]
  apply congrArg _
  funext g
  have s : address ∘ (fun i => extendAddr m a (g i)) =
      (fun i => Coast.Native.extendAddr (metadata m) (address ∘ a) (g i)) := funext fun _ => old _ _ _
  rw [distinct,value,s]
end
end KnotRoundTrip.Next.Shore
