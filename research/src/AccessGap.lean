import HierarchyList

/-! The same fixed K15 stack in the two models. For ordinary inputs
the cell languages are supplied by P predicates. With oracle access
there need not be any ordinary PH presentation of the accepted language,
even though each individual Boolean slice has a short description. -/
namespace BarrierRoundTrip.AccessGap
open Complexity OracleDiagonal
open ProjectedDensity (Witness)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

abbrev W := List Bool
def address (r s : Corner) (w : W) :=
  [true,r.1,r.2.1,r.2.2,s.1,s.2.1,s.2.2] ++ w
def stackAt (B : BooleanOracle) (m n : ℕ) : Stack.Tables m n :=
  fun a i j w => B (address i j (List.ofFn (Fin.append a w)))

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]

theorem read_cell (i : ι) (D : Wiring.Port K) (A : Oracle K)
    (r s : Corner) {n : ℕ} (w : Witness n) :
    Wiring.read i D A (address r s (List.ofFn w)) =
      HiddenPanel.panel (A n).label (A n).word r s w := by
  have read (z : W) :
      Wiring.read i D A (address r s z) =
        HiddenPanel.panel (A z.length).label (A z.length).word r s z.get := by
    change (Tree.bit z.length i r s z.get Tree.leaf).run A = _
    rw [Tree.run_bit];rfl
  generalize eq : List.ofFn w = z
  have same : n = z.length := by rw [← eq,List.length_ofFn]
  subst n
  have words : w = z.get := List.ofFn_injective (eq.trans (List.ofFn_get z).symm)
  rw [words,read]

theorem panel (i : ι) (D : Wiring.Port K) (A : Oracle K) (m n : ℕ) :
    stackAt (Wiring.read i D A) m n =
      Stack.split (HiddenPanel.panel (A (m+n)).label (A (m+n)).word) := by
  funext a r s w
  exact read_cell i D A r s _

def represents (B : BooleanOracle) (L : Language) : Prop :=
  ∀ (x : W) (m n : ℕ), x.length = m+n →
    (x ∈ L ↔ Stack.accepts K15Code.f (stackAt B m n))

theorem exact (i : ι) (D : Wiring.Port K) (A : Oracle K) :
    represents (Wiring.read i D A) (Relative.target A) := by
  intro x m n len
  change (A x.length).label = true ↔ _
  rw [panel,len,Stack.hidden_iff SecondExchange.odd_k15]

theorem side_fast (B : BooleanOracle) (L : Language)
    (side : ∀ x, B (false::x) = true ↔ x ∈ L) : Relative.fast B L := by
  have eq : L = {w | B ([false] ++ w) = true} := Set.ext fun x => (side x).symm
  refine ⟨0,1,OracleWitness.machine [false],fun n => n+6,?_,?_⟩
  · exact BigO.add (by simpa using BigO.refl (fun n : ℕ => n)) (BigO.const_le_pow 6 1)
  · rw [eq]
    exact OracleWitness.decides _ _

/-- General version: the new target can avoid any prescribed countable
list of candidate languages. Neither A nor an effective list is assumed
as part of the description of an ordinary panel verifier. -/
theorem separated [∀ i, Fintype (K i)] (i : ι) (D : Wiring.Port K)
    (one : ∀ z, (D z).depth ≤ 1) (listed : ℕ → Language) :
    ∃ A : Oracle K, let B := Wiring.read i D A
      let L := Relative.target A
      represents B L ∧ Relative.both B L ∧ ¬Relative.fast B L ∧ ∀ j, L ≠ listed j := by
  let aux : ℕ → Wiring.Port K
    | 0 => D
    | j+1 => fun w => .leaf (decide (w ∈ listed j))
  have cheap (j : ℕ) (z : W) : (aux j z).depth ≤ 1 := by
    cases j
    · exact one _
    · exact Nat.zero_le _
  obtain ⟨A,h⟩ := Relative.common i aux cheap
  refine ⟨A,exact i D A,(h 0).1,(h 0).2,fun j eq => (h (j+1)).2 ?_⟩
  apply side_fast
  intro x
  rw [eq]
  exact decide_eq_true_iff

/-- No assumption P=NP, P≠NP, or pseudorandomness. A single choice of
B works for all programs, clocks, and splittings of the witness length.
The side oracle U is fixed first. -/
theorem oracle_stack (U : BooleanOracle) :
    ∃ (B : BooleanOracle) (L : Language), (∀ x, B (false::x) = U x) ∧
      represents B L ∧ Relative.both B L ∧ ¬Relative.fast B L ∧ L ∉ PH := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let D : Wiring.Port (fun _ : Unit => ZMod 2) := fun z => .leaf (U z)
  obtain ⟨list,cover⟩ := HierarchyList.list_ph
  obtain ⟨A,rep,yes,no,out⟩ := separated () D (fun _ => Nat.zero_le _) list
  refine ⟨Wiring.read () D A,Relative.target A,fun _ => rfl,rep,yes,no,fun h => ?_⟩
  obtain ⟨j,eq⟩ := cover _ h
  exact out j eq.symm

/-- Even just preserving the final label by an ordinary public
second-level presentation, without recovering its rows, is impossible
for this oracle. The quantifiers are over ONE uniform presentation. -/
theorem no_public_form (U : BooleanOracle) :
    ∃ (B : BooleanOracle) (L : Language), (∀ x, B (false::x) = U x) ∧
      represents B L ∧ Relative.both B L ∧ ¬Relative.fast B L ∧
      ¬ ∃ p q V, UniformStack.publicRules V ∧ ∀ x, x ∈ L ↔
        Stack.accepts K15Code.f (Stack.explicit p q V x) := by
  obtain ⟨B,L,ext,rep,yes,no,beyond⟩ := oracle_stack U
  exact ⟨B,L,ext,rep,yes,no,fun h => beyond
    (SigmaP_subset_PH 2 ((Stack.class_iff SecondExchange.odd_k15 L).mpr h))⟩

end
end BarrierRoundTrip.AccessGap

#print axioms BarrierRoundTrip.AccessGap.read_cell
#print axioms BarrierRoundTrip.AccessGap.exact
#print axioms BarrierRoundTrip.AccessGap.separated
#print axioms BarrierRoundTrip.AccessGap.oracle_stack
#print axioms BarrierRoundTrip.AccessGap.no_public_form
