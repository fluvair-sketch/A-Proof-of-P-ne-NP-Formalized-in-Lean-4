import AccessGap

/-! Give the return algorithm, in addition to its hidden panel and a
fixed auxiliary port, a freely queryable ordinary PH language. The
language may be chosen after the panel oracle has been fixed. -/
namespace BarrierRoundTrip.ExtraOracle
open Complexity _root_.BarrierRoundTrip.Relative OracleDiagonal AccessGap
open scoped Classical
noncomputable section
abbrev Word := List Bool

def plus (B : BooleanOracle) (H : Language) : BooleanOracle
  | true :: z => B (true::z)
  | false :: false :: z => B (false::z)
  | false :: true :: z => decide (z ∈ H)
  | _ => false

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]
def port (D : Wiring.Port K) (H : Language) : Wiring.Port K
  | [] => .leaf false
  | false::z => D z
  | true::z => .leaf (decide (z ∈ H))

theorem plus_eq (i : ι) (A : Oracle K) (D : Wiring.Port K) (H : Language) :
    plus (Wiring.read i D A) H = Wiring.read i (port D H) A := by
  funext z
  cases z with
  | nil => rfl
  | cons b z =>
    cases b with
    | false =>
      cases z with
      | nil => rfl
      | cons c tail => cases c <;> rfl
    | true =>
      simp only [plus,Wiring.read]
      have same : Wiring.joined i D (true::z) = Wiring.joined i (port D H) (true::z) := by
        -- Six header bits are needed before this branch can issue a query.
        cases z with
        | nil => rfl
        | cons _ z =>
          cases z with
          | nil => rfl
          | cons _ z =>
            cases z with
            | nil => rfl
            | cons _ z =>
              cases z with
              | nil => rfl
              | cons _ z =>
                cases z with
                | nil => rfl
                | cons _ z => cases z <;> rfl
      rw [same]

theorem stronger [∀ i, Fintype (K i)] (i : ι) (D : Wiring.Port K)
    (one : ∀ z, (D z).depth ≤ 1) :
    ∃ A : Oracle K,
      let B := Wiring.read i D A
      let L := target A
      represents B L ∧ both B L ∧ ¬fast B L ∧ ∀ H ∈ PH, ¬fast (plus B H) L := by
  obtain ⟨enum,cover⟩ := HierarchyList.list_ph
  let ports : ℕ → Wiring.Port K
    | 0 => D
    | j+1 => port D (enum j)
  have cheap (j : ℕ) (z : Word) : (ports j z).depth ≤ 1 := by
    cases j with
    | zero => exact one _
    | succ j =>
      cases z with
      | nil => exact Nat.zero_le _
      | cons b z =>
        cases b
        · exact one _
        · exact Nat.zero_le _
  obtain ⟨A,h⟩ := Relative.common i ports cheap
  refine ⟨A,AccessGap.exact i D A,(h 0).1,(h 0).2,fun H mem => ?_⟩
  obtain ⟨j,eq⟩ := cover _ mem
  rw [plus_eq,← eq]
  exact (h (j+1)).2

/-- In particular, a bounded existential--universal solver for any
public matrix may be treated as an extra decision oracle. -/
theorem side_and_stack (U : BooleanOracle) :
    ∃ (B : BooleanOracle) (L : Language), (∀ x, B (false::x) = U x) ∧
      represents B L ∧ both B L ∧ ¬fast B L ∧
      (∀ H ∈ PH, ¬fast (plus B H) L) ∧
      ∀ p q V, UniformStack.publicRules V →
        ¬fast (plus B (UniformStack.lang K15Code.f p q V)) L := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let D : Wiring.Port (fun _ : Unit => ZMod 2) := fun z => .leaf (U z)
  obtain ⟨A,rep,cert,base,all⟩ := stronger () D (fun _ => Nat.zero_le _)
  exact ⟨Wiring.read () D A,target A,fun _ => rfl,rep,cert,base,all,
    fun p q _ publicV => all _ (SigmaP_subset_PH 2 (UniformStack.upper _ p q publicV))⟩

end
end BarrierRoundTrip.ExtraOracle

#print axioms BarrierRoundTrip.ExtraOracle.stronger
#print axioms BarrierRoundTrip.ExtraOracle.side_and_stack
