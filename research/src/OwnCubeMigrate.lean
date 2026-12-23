import OwnSelectProofCode

/-! Exact transfer of a fixed code and a fixed noninitial row between
equal-length self-packets. The input is the actual long tape. Only a
successor query can inspect it, at the input head decoded from the row. -/
namespace CoastlineQ.Own.Cube.Migrate
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native
open Quant
open NativeJoin (Old)
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j : ℕ}

theorem deadline (i : ℕ) :
    Shore.lengthBound A i = 2^(2*(Shore.page A i).length+2) :=
  congrArg (fun n => (2:ℕ)^n) (original_width (total:=Shore.total A i) _
    (room (machine A))).2.1

theorem fields (same : (Shore.page A i).length = (Shore.page A j).length) :
    Shore.span A i = Shore.span A j ∧
    Shore.lengthBound A i = Shore.lengthBound A j ∧
    Shore.width (Shore.page A i) = Shore.width (Shore.page A j) := by
  rw [Shore.packet_length,Shore.packet_length,deadline,deadline,
    Shore.time_level,Shore.time_level,same]
  exact ⟨rfl,rfl,rfl⟩

theorem legal (same : (Shore.page A i).length = (Shore.page A j).length) (C : RawCircuit) :
    (C.WellFormed (width (Shore.span A i)) ∧ C.encode.length ≤ (Shore.page A i).length^3) ↔
    (C.WellFormed (width (Shore.span A j)) ∧ C.encode.length ≤ (Shore.page A j).length^3) := by
  rw [(fields A same).1,same]

def letter (i p : ℕ) := (rawCompilerCheckpoint A (Shore.suffix i)).input.cells p

theorem input (i p : ℕ) :
    letter A i p =
      (Tape.init ((encodeDesc (machine A) ++ List.replicate i false).map Γ.ofBool)).cells p :=
  rfl

/-- Cell 0 is the marker. The first padding cell is at description length + 1. -/
def Across (i j p : ℕ) :=
  (encodeDesc (machine A)).length + min i j < p ∧
    p ≤ (encodeDesc (machine A)).length + max i j

theorem compare_letters {α : Type} (i j p : ℕ) (f : Γ → α) :
    f (letter A i p) = f (letter A j p) ↔ (Across A i j p → f Γ.blank = f Γ.zero) := by
  rw [input,input]
  unfold Across
  cases p with
  | zero =>
    rw [Tape.init_cells_zero,Tape.init_cells_zero]
    exact iff_of_true rfl (fun h => (Nat.not_lt_zero _ h.1).elim)
  | succ p =>
    rw [Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map]
    by_cases early : p < (encodeDesc (machine A)).length
    · rw [List.getElem?_append_left early,List.getElem?_append_left early]
      exact iff_of_true rfl (fun h => by omega)
    have late := le_of_not_gt early
    rw [List.getElem?_append_right late,List.getElem?_append_right late,
      List.getElem?_replicate,List.getElem?_replicate]
    split <;> split
    · exact iff_of_true rfl (fun h => by omega)
    · exact ⟨fun h _ => h.symm,fun h => (h (by omega)).symm⟩
    · exact ⟨fun h _ => h,fun h => h (by omega)⟩
    exact iff_of_true rfl (fun h => by omega)

theorem letter_diff (i j p : ℕ) : letter A i p ≠ letter A j p ↔ Across A i j p := by
  have h := compare_letters A i j p id
  simp only [id_eq,reduceCtorEq,imp_false] at h
  exact (not_congr h).trans not_not

/-- Use the same decoded metadata, writable addresses and old values.
Both nextMeta and every nextCell consult only the supplied letter. -/
def post (P : Quant.Packet) (H : BoolInv 2 P.D.toTM.Q) (t : ℕ) (m : Meta P.D.toTM.Q)
    (a : Addr) (v : Old) (u : Γ) :=
  H (t+1) (nextMeta P.D.toTM (fun _ => u) m (v (.inr false)) (v (.inr true))) a
    (fun l => nextCell P.D.toTM (fun _ => u) m (v (.inr false)) (v (.inr true))
      (a l) (v (.inl l)))

private theorem rule (P : Quant.Packet) (c : Cfg 1 P.D.toTM.Q) (H : BoolInv 2 P.D.toTM.Q)
    (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old) :
    testTrial P.D.toTM c P.d H (.closure t m a v) = true ↔
      (Quant.Staged.active P t m a v → NativeJoin.prior H t m a v = true →
        post P H t m a v (c.input.cells m.inputHead) = true) :=
  Quant.Stop.transition {P with cfg := c} H t m a v

abbrev decode (i : ℕ) (r : Bits) :=
  decodeTrialBits (k:=2) (Shore.span A i) (nativeTrialDecodeState (machine A)) r

abbrev read (i : ℕ) (C : RawCircuit) :=
  invariantOfCode (k:=2) (machine A) (Shore.span A i) C

private theorem forbid_cfg (M : TM 1) (c c' : Cfg 1 M.Q) (d : ℕ)
    (H : BoolInv 2 M.Q) (t : ℕ) (m : Meta M.Q) (a : Addr) (v : Ink) :
    testTrial M c d H (.forbid t m a v) = testTrial M c' d H (.forbid t m a v) := rfl

variable {r : Bits} {t : ℕ} {m : Meta (machine A).toTM.Q} {a : Addr}
  (same : (Shore.page A i).length = (Shore.page A j).length) (C : RawCircuit)
include same

private theorem pair {z : Trial 2 (machine A).toTM.Q} (dec : decode A i r = some z) :
    Shore.rawTest (Shore.page A i) C.encode r = Shore.rawTest (Shore.page A j) C.encode r ↔
      testTrial (machine A).toTM (Select.packet A i).cfg (Shore.lengthBound A i) (read A i C) z =
      testTrial (machine A).toTM (Select.packet A j).cfg (Shore.lengthBound A i) (read A i C) z := by
  obtain ⟨w,d,_⟩ := fields A same
  rw [Shore.worker,Shore.worker,← w,← d]
  have test (s : ℕ) := testTrialBits_valid (machine A).toTM (Select.packet A s).cfg
    (Shore.lengthBound A i) (Shore.span A i) (nativeTrialDecodeState (machine A))
    (read A i C) r z dec
  refine Iff.trans ?_ (iff_of_eq (congrArg₂ Eq (test i) (test j)))
  exact ⟨fun h => (List.cons.inj h).1,fun h => congrArg (fun b => [b]) h⟩

theorem forbid {v : Ink} (dec : decode A i r = some (.forbid t m a v)) :
    Shore.rawTest (Shore.page A i) C.encode r = Shore.rawTest (Shore.page A j) C.encode r := by
  exact (pair A same C dec).mpr (forbid_cfg _ _ _ _ _ _ _ _ _)

theorem malformed (dec : decode A i r = none) :
    Shore.rawTest (Shore.page A i) C.encode r = [true] ∧
    Shore.rawTest (Shore.page A j) C.encode r = [true] := by
  rw [Shore.worker,Shore.worker,← (fields A same).1]
  unfold decode machine at dec
  simp only [testTrialBits,dec,and_self]

theorem keep_iff {v : Old} (dec : decode A i r = some (.closure t m a v)) :
    Shore.rawTest (Shore.page A i) C.encode r = Shore.rawTest (Shore.page A j) C.encode r ↔
      (Quant.Staged.active (Select.packet A i) t m a v →
       NativeJoin.prior (read A i C) t m a v = true →
       Across A i j m.inputHead →
       post (Select.packet A i) (read A i C) t m a v Γ.blank =
       post (Select.packet A i) (read A i C) t m a v Γ.zero) := by
  refine ((pair A same C dec).trans Bool.eq_iff_iff).trans ?_
  let P := Select.packet A i
  let H := read A i C
  let f := post P H t m a v
  have left := rule P (Select.packet A i).cfg H t m a v
  have right := rule P (Select.packet A j).cfg H t m a v
  refine (iff_congr left right).trans ?_
  have letters := compare_letters A i j m.inputHead f
  constructor
  · intro h on old
    apply letters.mp
    exact Bool.eq_iff_iff.mpr ⟨fun q => h.mp (fun _ _ => q) on old,
      fun q => h.mpr (fun _ _ => q) on old⟩
  intro h
  exact ⟨fun q on old => (Bool.eq_iff_iff.mp (letters.mpr (h on old))).mp (q on old),
    fun q on old => (Bool.eq_iff_iff.mp (letters.mpr (h on old))).mpr (q on old)⟩

theorem keep {v : Old} (dec : decode A i r = some (.closure t m a v))
    (outside : ¬ Across A i j m.inputHead) :
    Shore.rawTest (Shore.page A i) C.encode r = Shore.rawTest (Shore.page A j) C.encode r :=
  (keep_iff A same C dec).mpr (fun _ _ h => (outside h).elim)

end
end CoastlineQ.Own.Cube.Migrate
#print axioms CoastlineQ.Own.Cube.Migrate.fields
#print axioms CoastlineQ.Own.Cube.Migrate.legal
#print axioms CoastlineQ.Own.Cube.Migrate.letter_diff
#print axioms CoastlineQ.Own.Cube.Migrate.forbid
#print axioms CoastlineQ.Own.Cube.Migrate.malformed
#print axioms CoastlineQ.Own.Cube.Migrate.keep_iff
#print axioms CoastlineQ.Own.Cube.Migrate.keep
