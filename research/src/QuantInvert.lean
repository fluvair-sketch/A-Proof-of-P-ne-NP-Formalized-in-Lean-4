import ThirdWires

/-! Every Boolean relabelling can be implemented by replacing just the
last gate. The gate count and all earlier absolute wire indices stay fixed. -/
namespace CoastlineQ.Quant.Invert
open Complexity Complexity.CircuitCode

private def flipGate (g : RawGate) : RawGate :=
  ⟨match g.op with | .and => .or | .or => .and,
    g.input₀, g.input₁, !g.negated₀, !g.negated₁⟩

private theorem flip_eval (g : RawGate) (a b : Bool) :
    (flipGate g).eval a b = !g.eval a b := by
  obtain ⟨op, i, j, l, r⟩ := g
  cases op <;> cases l <;> cases r <;> cases a <;> cases b <;> rfl

private theorem replace {n : ℕ} {g : RawGate} (pos : 0 < n) (ok : g.WellFormedAt n)
    (f : Bool → Bool) :
    ∃ h : RawGate, h.WellFormedAt n ∧ h.input₀ + h.input₁ ≤ g.input₀ + g.input₁ ∧
      ∀ v : ℕ → Bool, h.eval (v h.input₀) (v h.input₁) =
        f (g.eval (v g.input₀) (v g.input₁)) := by
  by_cases c : f false = f true
  · have same (b : Bool) : f b = f false := by cases b; rfl; exact c.symm
    let h : RawGate := ⟨if f false then .or else .and, 0, 0, false, true⟩
    refine ⟨h, ⟨pos, pos⟩, Nat.zero_le _, fun v => ?_⟩
    rw [same (g.eval _ _)]
    dsimp only [h]
    cases f false <;> cases v 0 <;> rfl
  have two : (∀ b, f b = b) ∨ (∀ b, f b = !b) := by
    cases a : f false <;> cases b : f true <;> simp [a, b] at c
    · left; intro u; cases u <;> assumption
    right; intro u; cases u <;> assumption
  rcases two with eq | neg
  · exact ⟨g, ok, le_rfl, fun _ => (eq _).symm⟩
  exact ⟨flipGate g, ok, le_rfl, fun v =>
    (flip_eval g (v g.input₀) (v g.input₁)).trans (neg _).symm⟩

private theorem empty (W : ℕ) : RawCircuit.TopologicallyWellFormed W [] := by
  simp [RawCircuit.TopologicallyWellFormed]

private theorem valid (W : ℕ) (A : RawCircuit) (g : RawGate) :
    RawCircuit.WellFormed W (A ++ [g]) ↔
      A.TopologicallyWellFormed W ∧ g.WellFormedAt (W + A.length) := by
  rw [RawCircuit.WellFormed, RawCircuit.topologicallyWellFormed_append_internal,
    RawCircuit.topologicallyWellFormed_cons]
  simp [empty]

private theorem cost (A : RawCircuit) (g : RawGate) :
    (RawCircuit.encode (A ++ [g])).length = A.encode.length + g.input₀ + g.input₁ + 6 := by
  simp only [RawCircuit.encode, List.length_append, List.length_cons, List.length_nil,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, RawGate.encode,
    NatCode.encode, List.length_replicate]
  omega

private theorem last (A : RawCircuit) (g : RawGate) (x : List Bool)
    (ok : A.TopologicallyWellFormed x.length) (validG : g.WellFormedAt (x.length + A.length)) :
    (RawCircuit.eval? (A ++ [g]) x).getD false =
      g.eval (NativeJoin.pin A g.input₀ x) (NativeJoin.pin A g.input₁ x) := by
  have left := NativeJoin.from_pool ok validG.1
  have right := NativeJoin.from_pool ok validG.2
  have run := NativeJoin.output (NativeJoin.push g.op g.negated₀ g.negated₁ left right).2
  exact congrArg (fun r : Option Bool => r.getD false) run

theorem relabel {W : ℕ} {C : RawCircuit} (pos : 0 < W) (ok : C.WellFormed W)
    (f : Bool → Bool) :
    ∃ D : RawCircuit, D.WellFormed W ∧ D.encode.length ≤ C.encode.length ∧
      ∀ x : List Bool, x.length = W → (D.eval? x).getD false = f ((C.eval? x).getD false) := by
  obtain ⟨A, g, rfl⟩ : ∃ A : RawCircuit, ∃ g : RawGate, C = A ++ [g] :=
    ⟨C.dropLast, C.getLast ok.1, (List.dropLast_append_getLast ok.1).symm⟩
  obtain ⟨pre, gate⟩ := (valid W A g).mp ok
  obtain ⟨h, good, price, same⟩ := replace (by omega) gate f
  refine ⟨A ++ [h], (valid W A h).mpr ⟨pre, good⟩, ?_, ?_⟩
  · rw [cost, cost]
    omega
  intro x len
  subst W
  rw [last A h x pre good, last A g x pre gate]
  exact same (fun i => NativeJoin.pin A i x)

theorem bit {W : ℕ} (i : ℕ) (lt : i < W) :
    ∃ C : RawCircuit, C.WellFormed W ∧ C.encode.length = 2*i+7 ∧
      ∀ x : List Bool, x.length = W → (C.eval? x).getD false = x[i]?.getD false := by
  let g : RawGate := ⟨.or, i, i, false, false⟩
  have good : g.WellFormedAt (W + ([] : RawCircuit).length) := ⟨lt, lt⟩
  refine ⟨[] ++ [g], (valid W [] g).mpr ⟨empty W, good⟩, ?_, ?_⟩
  · rw [cost]
    change 1 + i + i + 6 = 2*i+7
    omega
  intro x len
  subst W
  rw [last [] g x (empty _) good]
  have read : NativeJoin.pin [] i x = x[i]?.getD false := by
    simp [NativeJoin.pin, RawCircuit.evalAux?]
  dsimp only [g]
  rw [read]
  cases x[i]?.getD false <;> rfl

end CoastlineQ.Quant.Invert
#print axioms CoastlineQ.Quant.Invert.relabel
#print axioms CoastlineQ.Quant.Invert.bit
