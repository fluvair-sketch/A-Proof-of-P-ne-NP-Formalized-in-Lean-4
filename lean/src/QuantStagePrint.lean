import QuantPrint
import ThirdFields

/-! One native circuit for the label answer and the stage-dependent output
condition. Both formulas and all six field reads are charged before applying
the encoder bound. No extra bits are appended to a serialized circuit. -/
namespace CoastlineQ.Quant.Print
open Complexity Complexity.CircuitCode Complexity.TM KnotRoundTrip.Next.Coast
open BoolFormula (var tru conj disj neg)
open scoped Classical
noncomputable section

def StageFits (D : TMDesc) (w : ℕ) (on : CoastlineQ.NativeJoin.Stage D.toTM.Q)
    (Z : BoolFormula) : Prop :=
  (∀ j ∈ Z.vars, j < Native.width w) ∧
  ∀ t m a v, Z.eval (Table.atBit (Native.query D w t m a v)) = on t m

theorem stageFits_always (D : TMDesc) (w : ℕ) :
    StageFits D w (fun _ _ => true) tru :=
  ⟨by simp [BoolFormula.vars], fun _ _ _ _ => rfl⟩

def stageCharge (w B K z : ℕ) :=
  Table.price w (((2*B+5)*K - (2*B+4)) + z + 18)

private def slotFormula (tag hi lo : ℕ) :=
  disj (neg (var tag)) (disj (var hi) (neg (var lo)))

def safeFormula (w : ℕ) :=
  conj (slotFormula (5*w) (7*w+2) (7*w+3)) (slotFormula (6*w+1) (7*w+4) (7*w+5))

theorem safeFormula_size (w : ℕ) : (safeFormula w).size = 15 := rfl

theorem safeFormula_vars (w : ℕ) : ∀ j ∈ (safeFormula w).vars, j < Native.width w := by
  intro j hj
  simp only [safeFormula, slotFormula, BoolFormula.vars, Finset.mem_union,
    Finset.mem_singleton] at hj
  unfold Native.width
  omega

theorem safeFormula_eval (D : TMDesc) (w t : ℕ) (m : Native.Meta D.toTM.Q)
    (a : Native.Addr) (v : Native.Ink) :
    (safeFormula w).eval (Table.atBit (Native.query D w t m a v)) =
      NativeJoin.safePair a v := by
  obtain ⟨ta, tb, ha, la, hb, lb⟩ := NativeJoin.get D w t m a v
  simp only [safeFormula, slotFormula, BoolFormula.eval, Table.atBit, ta, tb, ha, la, hb, lb,
    Option.getD_some, NativeJoin.decode, NativeJoin.safePair]

def stageFormula (w : ℕ) (G Z : BoolFormula) := conj G (disj (neg Z) (safeFormula w))

theorem stageFormula_size (w : ℕ) (G Z : BoolFormula) :
    (stageFormula w G Z).size = G.size + Z.size + 18 := by
  simp only [stageFormula, BoolFormula.size, safeFormula_size]
  omega

theorem emit_stage {α : Type} [Fintype α] {D : TMDesc} {w B : ℕ} {φ : Bits → α}
    {on : CoastlineQ.NativeJoin.Stage D.toTM.Q} {Z : BoolFormula}
    (cheap : Affordable (Native.width w) B φ) (flag : StageFits D w on Z)
    (answer : α → Bool) :
    ∃ C : RawCircuit, C.WellFormed (Native.width w) ∧
      C.encode.length ≤ stageCharge (Native.width w) B (Fintype.card α) Z.size ∧
      Native.invariantOfCode (k:=2) D w C =
        CoastlineQ.NativeJoin.late (Native.applyAt D w (fun x => answer (φ x))) on := by
  let z := List.replicate (Native.width w) false
  have wz : z.length = Native.width w := List.length_replicate
  obtain ⟨G, vars, eval, size⟩ := tree cheap answer (A := Finset.univ)
    ⟨z, wz, Finset.mem_univ _⟩ (le_refl _)
  let P := stageFormula w G Z
  have fits (x : Bits) : Table.fits (Native.width w) {x} (fun y => P.eval (Table.atBit y)) P := by
    refine ⟨?_, fun _ _ => rfl⟩
    intro j hj
    simp only [P, stageFormula, BoolFormula.vars, Finset.mem_union] at hj
    rcases hj with hg | hz | hs
    · exact vars j hg
    · exact flag.1 j hz
    exact safeFormula_vars w j hs
  have pos : 0 < Native.width w := by unfold Native.width; omega
  obtain ⟨wf, enc, _⟩ := Table.compiled pos _ (fits z)
  refine ⟨P.compileRaw (Native.width w), wf, enc.trans (Table.mono ?_), ?_⟩
  · rw [Finset.card_univ] at size
    dsimp only [P]
    rw [stageFormula_size]
    omega
  funext t m a v
  have len : (Native.query D w t m a v).length = Native.width w := Native.fixed m a v
  have run := (Table.compiled pos _ (fits (Native.query D w t m a v))).2.2 _
    (Finset.mem_singleton_self _) len
  change ((P.compileRaw (Native.width w)).eval? (Native.query D w t m a v)).getD false =
    (answer (φ (Native.query D w t m a v)) && (!on t m || NativeJoin.safePair a v))
  rw [run]
  simp only [Option.getD_some, P, stageFormula, BoolFormula.eval, eval _ len (Finset.mem_univ _),
    flag.2 t m a v, safeFormula_eval]

end
end CoastlineQ.Quant.Print
#print axioms CoastlineQ.Quant.Print.emit_stage
