import BlendStation

/-! The join can fail only at a KEEP. For every active old row
its time controls failure by the conjunction of the two policies.
The remaining row format is independent of both formulas. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}

variable {Y : Policy} {q : Meta (desc n).toTM.Q} {a : Addr} {v : Old}

def mixed (q : Meta (desc n).toTM.Q) (a : Addr) :=
  ∀ i j, rowIndex i<rowIndex j → extendAddr q a i≠extendAddr q a j →
    lane (extendAddr q a i)≠lane (extendAddr q a j)

theorem all_pairs (u : models n Y C) (e : q.state.val=2)
    (s : Staged.active (pack n) t q a v) :
    prior (Pivot.bit (pack n) C) t q a v=true ↔ mixed q a ∧ Y false t ∧ Y true t := by
  constructor
  · intro x
    refine ⟨fun i j r h => ?_, activePair u e s x⟩
    have g := CoastlineQ.Quant.Tickets.take x i j r h
    exact (((u t q _ _).mp g).resolve_left (by omega)).2.1
  rintro ⟨g,x,y⟩
  apply CoastlineQ.Quant.Tickets.build
  intro i j r h
  apply (u _ _ _ _).mpr
  refine .inr ⟨e,g i j r h,?_⟩
  generalize lane _=b
  cases b
  · exact x
  exact y

def gate (n : ℕ) (r : Bits) (t : ℕ) :=
  ∃ q a v, Pick.unpack n r=some (.closure t q a v) ∧
    Staged.active (pack n) t q a v ∧ q.state.val=2 ∧ mixed q a

theorem ordered (l : gate n r t) (d : gate n r j) : t=j := by
  obtain ⟨_,_,_,a,_⟩ := l
  obtain ⟨_,_,_,b,_⟩ := d
  exact (Trial.closure.inj (Option.some.inj (a.symm.trans b))).1

theorem physical (n : ℕ) (C : RawCircuit) (r : Bits) :
    rawTest (Pick.page n) C.encode r=[true] ↔
      testTrialBits (desc n).toTM (checkpoint (desc n)) (deadline (desc n)) (arity n)
      (nativeTrialDecodeState (desc n)) (Pivot.bit (pack n) C) r=true := by
  rw [rawTest,Pick.page,checker (Pick.actual n),List.cons.injEq]
  exact and_iff_left rfl

theorem iff_both (u : models n Y C) (r : Bits) :
    rawTest (Pick.page n) C.encode r≠[true] ↔ ∃ t, gate n r t ∧ Y false t ∧ Y true t := by
  rw [ne_eq,physical]
  unfold gate Pick.unpack testTrialBits Pick.arity
  cases d : decodeTrialBits (k:=2) (wires (desc n)) (nativeTrialDecodeState (desc n)) r with
  | none => simp
  | some test =>
    cases test with
    | initial a =>
      have p : Pivot.bit (pack n) C 0 (viewMeta (checkpoint (desc n))) a
          (fun j => viewCell (checkpoint (desc n)) (a j))=true :=
        (u _ _ _ _).mpr (.inl rfl)
      simp only [testTrial]
      split
      · exact iff_of_false (fun h => h p) (by simp)
      simp
    | forbid t m a v =>
      have y : m.state=(desc n).toTM.qhalt → Pivot.bit (pack n) C t m a v=false := by
        intro k
        rw [Bool.eq_false_iff]
        intro x
        have one : m.state.val=1 := congrArg Fin.val k
        rcases (u _ _ _ _).mp x with h|⟨h,_⟩ <;> omega
      simp only [testTrial]
      split
      · next g => simp [y g.2.1]
      simp
    | closure t m a v =>
      simp only [Option.some.injEq,Trial.closure.injEq]
      apply Iff.trans (not_congr (Stop.transition (pack n) (Pivot.bit (pack n) C) t m a v))
      constructor
      · intro f
        push Not at f
        obtain ⟨ok,x,y⟩ := f
        have p := (u _ _ _ _).mp (heads_available x)
        have e : m.state.val=2 := by
          rcases p with h|h
          · exact (y ((u _ _ _ _).mpr (.inl (stays h v)))).elim
          exact h.1
        obtain ⟨b,g⟩ := (all_pairs u e ok).mp x
        exact ⟨t,⟨m,a,v,⟨rfl,rfl,rfl,rfl⟩,ok,e,b⟩,g⟩
      rintro ⟨_,⟨_,_,_,⟨rfl,rfl,rfl,rfl⟩,ok,e,b⟩,g⟩ x
      have m₀ := goes e v
      have y := (u _ _ _ _).mp (x ok ((all_pairs u e ok).mpr ⟨b,g⟩))
      rcases y with h|⟨h,_⟩ <;> omega

end
end KnotRoundTrip.Next.Shore.Blend
