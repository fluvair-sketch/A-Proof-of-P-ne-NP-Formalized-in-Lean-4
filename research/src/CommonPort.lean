import GuardedExtension

/-! One oracle for a whole countable collection of extension interfaces,
the raw Boolean model, and every extra ordinary PH language. The oracle
is chosen only after the enumerated decoders and the side input are fixed. -/
namespace BarrierRoundTrip.Guarded
open Complexity OracleDiagonal
open scoped Classical
noncomputable section

structure Request {ι : Type*} (K : ι → Type) where
  n : ℕ
  i : ι
  atPoint : Vars n → K i
  readout : K i → Bool

abbrev Format {ι : Type*} (K : ι → Type) := W → Option (Request K)
variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]

def query (v : Request K) : Tree K :=
  .ask v.n v.i (v.atPoint ∘ some) (fun r => .leaf (v.readout (v.atPoint none * r)))

def answer (A : Oracle K) (v : Request K) :=
  v.readout (MvPolynomial.eval v.atPoint (ext A v.n v.i))

theorem correct (v : Request K) (A : Oracle K) :
    (query v).run A = answer A v := by
  rw [answer,evaluate,query,Tree.run,Tree.run]

def extra (U : BooleanOracle) (enc : Format K) : Wiring.Port K
  | [] => .leaf false
  | false :: z => .leaf (U z)
  | true :: z => match enc z with
    | none => .leaf false
    | some v => query v

def rich (i : ι) (U : BooleanOracle) (enc : Format K) (A : Oracle K) :=
  Wiring.read i (extra U enc) A

theorem ports (i : ι) (U : BooleanOracle) (enc : Format K) (A : Oracle K) :
    (∀ w, rich i U enc A (true::w) = base i A (true::w)) ∧
    (∀ w, rich i U enc A (false::false::w) = U w) ∧
    (∀ w v, enc w = some v → rich i U enc A (false::true::w) = answer A v) := by
  refine ⟨fun w => ?_,fun _ => rfl,fun w v eq => ?_⟩
  · unfold rich base Wiring.read
    cases w with
    | nil => rfl
    | cons a w =>
      cases w with
      | nil => rfl
      | cons b w =>
        cases w with
        | nil => rfl
        | cons c w =>
          cases w with
          | nil => rfl
          | cons d w =>
            cases w with
            | nil => rfl
            | cons e w => cases w <;> rfl
  · change (extra U enc (true::w)).run A = _
    rw [extra,eq]
    exact correct _ _

variable [∀ i, Fintype (K i)]

theorem cheap (U : BooleanOracle) (enc : Format K) (w : W) : (extra U enc w).depth ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons b w =>
    cases b
    · exact Nat.zero_le _
    · rw [extra]
      cases enc w with
      | none => exact Nat.zero_le _
      | some v =>
        change (query v).depth ≤ 1
        rw [query,Tree.depth]
        exact Nat.succ_le_succ (Finset.sup_le fun _ _ => le_rfl)

def fails (i : ι) (U : BooleanOracle) (enc : ℕ → Format K) (A : Oracle K) :=
  let L := Relative.target A
  ¬Relative.fast (base i A) L ∧ L ∉ PH ∧
  ∀ j, ¬Relative.fast (rich i U (enc j) A) L ∧
    ∀ H ∈ PH, ¬Relative.fast (ExtraOracle.plus (rich i U (enc j) A) H) L

theorem simultaneous (i : ι) (U : BooleanOracle) (enc : ℕ → Format K) :
    ∃ A : Oracle K, fails i U enc A := by
  obtain ⟨H,list⟩ := HierarchyList.list_ph
  let D : ℕ → Wiring.Port K
    | 0 => blank K
    | n+1 =>
      let code := Nat.unpair n
      match code.1 with
      | 0 => fun w => .leaf (decide (w ∈ H code.2))
      | 1 => extra U (enc code.2)
      | j+2 => ExtraOracle.port (extra U (enc j)) (H code.2)
  have cost (j : ℕ) (w : W) : (D j w).depth ≤ 1 := by
    match j with
    | 0 => exact Nat.zero_le _
    | n+1 =>
      simp only [D]
      cases Nat.unpair n with
      | mk u v =>
        match u with
        | 0 => exact Nat.zero_le _
        | 1 => exact cheap _ _ _
        | j+2 =>
          cases w with
          | nil => exact Nat.zero_le _
          | cons b w =>
            cases b
            · exact cheap _ _ _
            · exact Nat.zero_le _
  obtain ⟨A,miss⟩ := Relative.common i D cost
  have all (u v : ℕ) := (miss (Nat.pair u v + 1)).2
  refine ⟨A,(miss 0).2,?_,fun j => ⟨?_,?_⟩⟩
  · intro mem
    obtain ⟨j,eq⟩ := list _ mem
    have no := all 0 j
    simp only [D,Nat.unpair_pair] at no
    apply no
    apply AccessGap.side_fast
    intro x
    rw [← eq]
    exact decide_eq_true_iff
  · have t := all 1 j
    simp only [D,Nat.unpair_pair] at t
    exact t
  · intro H' mem
    obtain ⟨v,eq⟩ := list _ mem
    have t := all (j+2) v
    simp only [D,Nat.unpair_pair] at t
    unfold rich
    rw [ExtraOracle.plus_eq,← eq]
    exact t
end
end BarrierRoundTrip.Guarded

#print axioms BarrierRoundTrip.Guarded.correct
#print axioms BarrierRoundTrip.Guarded.ports
#print axioms BarrierRoundTrip.Guarded.simultaneous
