import ThirdWires

/-! Combine two arbitrary raw circuits over the same primary inputs.
The second circuit keeps every shared internal wire; only its absolute
gate indices move. One final gate reads the two designated outputs. -/
namespace CoastlineQ.Quant.Splice
open Complexity Complexity.CircuitCode

private def wire (W gap i : ℕ) := if i < W then i else i + gap

private def relocate (W gap : ℕ) (g : RawGate) : RawGate :=
  ⟨g.op, wire W gap g.input₀, wire W gap g.input₁, g.negated₀, g.negated₁⟩

private def pool (W : ℕ) (C D : RawCircuit) : RawCircuit :=
  C ++ D.map (relocate W C.length)

def splice (W : ℕ) (C D : RawCircuit) (op : AndOrOp) (negL negR : Bool) : RawCircuit :=
  let P := pool W C D
  P ++ [⟨op, W+C.length-1, W+P.length-1, negL, negR⟩]

theorem length_splice (W : ℕ) (C D : RawCircuit) (op : AndOrOp) (negL negR : Bool) :
    (splice W C D op negL negR).length = C.length + D.length + 1 := by
  simp [splice, pool, Nat.add_assoc]

private structure Aligned (W gap : ℕ) (u v : Array Bool) : Prop where
  base : W ≤ u.size
  size : v.size = u.size + gap
  same : ∀ i, v[wire W gap i]? = u[i]?

variable {W gap : ℕ} {u v s : Array Bool} {C D : RawCircuit}

private theorem extend (h : Aligned W gap u v) (b : Bool) :
    Aligned W gap (u.push b) (v.push b) := by
  have base := h.base
  have size := h.size
  refine ⟨by rw [Array.size_push]; omega, by rw [Array.size_push, Array.size_push]; omega, ?_⟩
  intro i
  have edge : wire W gap i = v.size ↔ i = u.size := by
    unfold wire
    split <;> omega
  simp only [Array.getElem?_push, edge, h.same]

private theorem simulate (D : RawCircuit) (h : Aligned W gap u v)
    (run : D.evalAux? u = some s) :
    ∃ t, RawCircuit.evalAux? (D.map (relocate W gap)) v = some t ∧ Aligned W gap s t := by
  induction D generalizing u v with
  | nil =>
    simp only [RawCircuit.evalAux?, Option.some.injEq] at run
    subst s
    exact ⟨v, rfl, h⟩
  | cons g rest ih =>
    cases l : u[g.input₀]? with
    | none => simp [RawCircuit.evalAux?, l] at run
    | some a =>
      cases r : u[g.input₁]? with
      | none => simp [RawCircuit.evalAux?, l, r] at run
      | some b =>
        simp only [RawCircuit.evalAux?, l, r] at run
        obtain ⟨t, ht, ht'⟩ := ih (extend h (g.eval a b)) run
        refine ⟨t, ?_, ht'⟩
        simp only [List.map_cons, RawCircuit.evalAux?, relocate, h.same, l, r]
        exact ht

private theorem run_output (a : C.WellFormed W) (x : List Bool) (len : x.length = W) :
    ∃ s, C.evalAux? x.toArray = some s ∧
      s[W+C.length-1]? = some ((C.eval? x).getD false) := by
  have ok : C.TopologicallyWellFormed x.toArray.size := by
    rw [List.size_toArray, len]
    exact a.2
  obtain ⟨s, run⟩ := Option.isSome_iff_exists.mp ((RawCircuit.evalAux?_isSome_iff _ _).mpr ok)
  have lt : W+C.length-1 < s.size := by
    rw [RawCircuit.evalAux?_size run, List.size_toArray, len]
    have := List.length_pos_iff.mpr a.1
    omega
  refine ⟨s, run, ?_⟩
  rw [RawCircuit.eval?, ite_eq_right (by simpa using a.1)]
  simp [run, len, lt]

private theorem start (len : u.size = W) (run : C.evalAux? u = some s) :
    Aligned W C.length u s := by
  have size := RawCircuit.evalAux?_size run
  refine ⟨len.ge, size, ?_⟩
  intro i
  unfold wire
  split
  · exact RawCircuit.evalAux?_preserves_prefix_internal run (by omega)
  rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

private theorem outputs (a : C.WellFormed W) (b : D.WellFormed W)
    (x : List Bool) (len : x.length = W) :
    let P := pool W C D
    P.TopologicallyWellFormed W ∧
      NativeJoin.stores P x (W+C.length-1) ((C.eval? x).getD false) ∧
      NativeJoin.stores P x (W+P.length-1) ((D.eval? x).getD false) := by
  intro P
  obtain ⟨s₁, h₁, l⟩ := run_output a x len
  obtain ⟨s₂, h₂, r⟩ := run_output b x len
  have size : x.toArray.size = W := by rw [List.size_toArray, len]
  obtain ⟨t, ht, aligned⟩ := simulate D (start size h₁) h₂
  have run : P.evalAux? x.toArray = some t := by
    rw [show P = C ++ D.map (relocate W C.length) from rfl,
      RawCircuit.evalAux?_append_internal, h₁]
    exact ht
  refine ⟨?_, ⟨t, run, ?_⟩, ⟨t, run, ?_⟩⟩
  · rw [← size]
    exact (RawCircuit.evalAux?_isSome_iff _ _).mp (by simp [run])
  · have lt := (Array.getElem?_eq_some_iff.mp l).choose
    exact (RawCircuit.evalAux?_preserves_prefix_internal ht lt).trans l
  have index : W + P.length - 1 = wire W C.length (W + D.length - 1) := by
    have := List.length_pos_iff.mpr b.1
    simp only [P, pool, List.length_append, List.length_map, wire]
    split <;> omega
  rw [index, aligned.same]
  exact r

theorem combine {W : ℕ} {C D : RawCircuit} (a : C.WellFormed W) (b : D.WellFormed W)
    (op : AndOrOp) (negL negR : Bool) :
    ∃ R : RawCircuit, R.WellFormed W ∧ R.length ≤ C.length + D.length + 1 ∧
      ∀ x : List Bool, x.length = W → (R.eval? x).getD false =
        (RawGate.mk op 0 0 negL negR).eval ((C.eval? x).getD false) ((D.eval? x).getD false) := by
  refine ⟨splice W C D op negL negR, ?_, (length_splice _ _ _ _ _ _).le, ?_⟩
  · have topo := (outputs a b (List.replicate W false) List.length_replicate).1
    have len : (pool W C D).length = C.length + D.length := by simp [pool]
    have pos := List.length_pos_iff.mpr a.1
    refine ⟨by simp [splice], ?_⟩
    dsimp only [splice]
    rw [RawCircuit.topologicallyWellFormed_append_internal, RawCircuit.topologicallyWellFormed_cons]
    refine ⟨topo, ?_, by simp [RawCircuit.TopologicallyWellFormed]⟩
    simp only [RawGate.WellFormedAt]
    omega
  intro x len
  obtain ⟨_, left, right⟩ := outputs a b x len
  have run := NativeJoin.output (NativeJoin.push op negL negR left right).2
  exact congrArg (fun r : Option Bool => r.getD false) run

end CoastlineQ.Quant.Splice
#print axioms CoastlineQ.Quant.Splice.length_splice
#print axioms CoastlineQ.Quant.Splice.combine
