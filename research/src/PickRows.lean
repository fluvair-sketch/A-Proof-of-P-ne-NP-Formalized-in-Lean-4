import PickStation

/-! An exact failure predicate for the unmodified packet worker.
All INIT and KEEP rows pass, even with counterfactual head data.
A FORBID time sees precisely the externally specified predicate. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open scoped Classical
noncomputable section

variable {n t : ℕ} {C : RawCircuit} {B : ℕ → Prop} {r : Bits}

def Models (n : ℕ) (B : ℕ → Prop) (C : RawCircuit) :=
  ∀ t m a v, invariantOfCode (k:=2) (desc n) (wires (desc n)) C t m a v=true ↔
    m.state=(desc n).toTM.qstart ∨ (m.state=(desc n).toTM.qhalt ∧ B t)

def unpack (n : ℕ) := decodeTrialBits (k:=2) (wires (desc n)) (nativeTrialDecodeState (desc n))
def terminal (n : ℕ) (r : Bits) (t : ℕ) :=
  ∃ m a v, unpack n r=some (.forbid t m a v) ∧ t≤deadline (desc n) ∧
    m.state=(desc n).toTM.qhalt ∧ distinctB a=true ∧ dangerB a v=true

theorem unroll (h : Models n B C) (r : Bits) :
    rawTest (page n) C.encode r≠[true] ↔ ∃ t, terminal n r t ∧ B t := by
  have sep := (actual n).stationary.1
  rw [rawTest,page,checker (actual n),ne_eq,List.cons.injEq]
  simp only [and_true,testTrialBits,terminal,unpack]
  cases e : decodeTrialBits (k:=2) (wires (desc n)) (nativeTrialDecodeState (desc n)) r with
  | none => simp
  | some x =>
    simp only [Option.some.injEq]
    cases x with
    | initial a =>
      simp only [testTrial]
      split
      · simp
        exact (h _ _ _ _).mpr (Or.inl rfl)
      simp
    | closure t m a v =>
      simp only [testTrial]
      split
      · next ok =>
        split
        · next all =>
          let f : Fin 2 → Fin 2 ⊕ Bool := Sum.inl
          have mono : StrictMono (fun i => rowIndex (f i)) := fun _ _ l => l
          obtain ⟨O,o,H⟩ := all_mono_selectors_covered f mono
          have p := (testAllKeep_iff _).mp all O o
          rw [←H] at p
          change (if distinctB a then invariantOfCode (desc n) (wires (desc n)) C t m a
            (fun i => v (.inl i)) else true)=true at p
          rw [ite_eq_left ok.2.2.1] at p
          have start := ((h _ _ _ _).mp p).resolve_right (fun k => ok.2.1 k.1)
          have next (wr wo : Γ) : (nextMeta (desc n).toTM (checkpoint (desc n)).input.cells
              m wr wo).state=(desc n).toTM.qstart := by
            unfold nextMeta
            dsimp only
            rw [start]
            exact state _ _ _ _
          simp [(h _ _ _ _).mpr (Or.inl (next _ _))]
        simp
      simp
    | forbid t m a v =>
      by_cases q : t≤deadline (desc n) ∧ m.state=(desc n).toTM.qhalt ∧
          distinctB a=true ∧ dangerB a v=true
      · simp [testTrial,q]
        exact (h _ _ _ _).trans (by simp [q.2.1,Ne.symm sep])
      simp only [testTrial,ite_eq_right q]
      simp [q]
theorem unique (p : terminal n r t) {s : ℕ} (q : terminal n r s) : t=s := by
  obtain ⟨_,_,_,p,_⟩ := p
  obtain ⟨_,_,_,q,_⟩ := q
  exact (Trial.forbid.inj (Option.some.inj (p.symm.trans q))).1

theorem addressed (n t : ℕ) (v : t≤deadline (desc n)) :
    ∃ r : Bits, r.length=Shore.width (page n) ∧ terminal n r t := by
  let D := desc n
  let m : Meta D.toTM.Q := ⟨D.toTM.qhalt,0,0,0⟩
  let a : Fin 2 → Writable := fun i => .out i.val
  let u : Fin 2 → Γ := fun _ => .one
  let b := N D+1
  have ok : trialAtMost b (deadline D) (.forbid t m a u) := by
    refine ⟨v,⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,fun i => ?_⟩
    change i.val≤N D+1+_
    omega
  obtain ⟨r,l,p⟩ := nativeTrialCodecCovers D b (deadline D) _ ok
  have same : wires D=nativeTrialWidth D b (deadline D) := by
    have z := PNPBlueprint.FixedAlternation.NativeSafety.uniformShortWidth_original
      D 2 (encodeDesc D) (encodeDesc D).length.bits
    exact (depth D).symm.trans (z.trans (by
      rw [show PNPBlueprint.FixedAlternation.NativeSafety.compactPacketRadius 2
        (encodeDesc D) (encodeDesc D).length.bits=b by exact (sizes D).1, time];rfl))
  rw [←same] at l p
  refine ⟨r,l.trans (shape D).symm,m,a,u,p,v,rfl,
    (distinctB_correct _).mpr (fun i j eq => Fin.ext (Writable.out.inj eq)),?_⟩
  exact (dangerB_correct _ _).mpr ⟨1,rfl,rfl⟩

theorem good (h : Models n B C) :
    Coast.Good body Shore.width (page n) C.encode ↔ ∀ t≤deadline (desc n), ¬B t := by
  constructor
  · intro g t l a
    obtain ⟨r,w,u⟩ := addressed n t l
    exact (unroll h _).mpr ⟨t,u,a⟩ ((applies _ _ _).mp (g r w)).2
  intro q r _
  refine (applies _ _ _).mpr ⟨valid_packet _,Classical.byContradiction fun s => ?_⟩
  obtain ⟨t,⟨_,_,_,_,l,_⟩,a⟩ := (unroll h _).mp s
  exact q _ l a

end
end KnotRoundTrip.Next.Shore.Pick
