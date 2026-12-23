import OwnCubeMigrate

/-! At the exact native checkpoint the same binary payload occurs
twice, in work cells and in the suffix of the output. Each INIT
can examine at most two underlying positions. The input tape is
not among the arguments of the initial invariant. -/
namespace CoastlineQ.Own.Cube.Migrate
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j : ℕ} {r : Bits} {a : Addr}

def prefixSize := 2*(encodeDesc (machine A)).length+2

theorem layout (i : ℕ) :
    Shore.page A i = pair (encodeDesc (machine A)) (Shore.total A i) := rfl

theorem equal_payload (same : (Shore.page A i).length=(Shore.page A j).length) :
    (Shore.total A i).length=(Shore.total A j).length := by
  rw [layout,layout,pair_length,pair_length] at same
  omega

theorem sameMeta (same : (Shore.page A i).length=(Shore.page A j).length) :
    viewMeta (Select.packet A i).cfg=viewMeta (Select.packet A j).cfg := by
  have ctrl : (Select.packet A i).cfg.state=(Select.packet A j).cfg.state :=
    (rawCompiler_checkpoint_state A (Shore.suffix i)).trans
      (rawCompiler_checkpoint_state A (Shore.suffix j)).symm
  change Meta.mk (Select.packet A i).cfg.state ((encodeDesc (machine A)).length+1)
    ((Shore.total A i).length+1) ((Shore.page A i).length+1)=
    Meta.mk (Select.packet A j).cfg.state ((encodeDesc (machine A)).length+1)
    ((Shore.total A j).length+1) ((Shore.page A j).length+1)
  rw [ctrl,equal_payload A same,same]
  rfl

/-- A physical address pointing at the marker or the fixed description
does not select a payload bit. Positions beyond the end read none. -/
def index : Writable → Option ℕ
  | .work 0 => none
  | .work (u+1) => some u
  | .out 0 => none
  | .out (u+1) => if u<prefixSize A then none else some (u-prefixSize A)

def changed (i j : ℕ) (u : ℕ) :=
  (Shore.total A i)[u]?≠(Shore.total A j)[u]?

private theorem symbol (b c : Option Bool) :
    (b.map Γ.ofBool).getD Γ.blank = (c.map Γ.ofBool).getD Γ.blank ↔ b=c := by
  rcases b with _|(_|_) <;> rcases c with _|(_|_) <;> decide

theorem origin (i j : ℕ) (p : Writable) :
    viewCell (Select.packet A i).cfg p≠viewCell (Select.packet A j).cfg p ↔
    ∃ u, index A p=some u ∧ changed A i j u := by
  cases p with
  | work u =>
    change (Tape.init ((Shore.total A i).map Γ.ofBool)).cells u ≠
      (Tape.init ((Shore.total A j).map Γ.ofBool)).cells u ↔ _
    cases u with
    | zero => simp [index,Tape.init_cells_zero]
    | succ u =>
      rw [Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map]
      simp [symbol,index,changed]
  | out u =>
    change (Tape.init ((Shore.page A i).map Γ.ofBool)).cells u ≠
      (Tape.init ((Shore.page A j).map Γ.ofBool)).cells u ↔ _
    cases u with
    | zero => simp [index,Tape.init_cells_zero]
    | succ u =>
      rw [Tape.init_cells_succ,Tape.init_cells_succ,List.getElem?_map,List.getElem?_map,
        layout,layout,pair,pair,ne_eq,symbol,index]
      have size : (delimit (encodeDesc (machine A))).length=prefixSize A := delimit_length _
      by_cases early : u<prefixSize A
      · rw [List.getElem?_append_left (early.trans_eq size.symm),
          List.getElem?_append_left (early.trans_eq size.symm),ite_eq_left early]
        simp
      have late : (delimit (encodeDesc (machine A))).length≤u := size.trans_le (le_of_not_gt early)
      rw [List.getElem?_append_right late,List.getElem?_append_right late,size,ite_eq_right early]
      simp [changed]

def touches (i j : ℕ) (a : Addr) := ∃ t u, index A (a t)=some u ∧ changed A i j u

theorem same_values (clean : ¬touches A i j a) :
    (fun t => viewCell (Select.packet A i).cfg (a t))=
    (fun t => viewCell (Select.packet A j).cfg (a t)) := by
  funext t
  exact Classical.byContradiction fun n => clean ⟨t,(origin A i j _).mp n⟩

def firstValue (i : ℕ) (C : RawCircuit) (a : Addr) :=
  read A i C 0 (viewMeta (Select.packet A i).cfg) a
    (fun t => viewCell (Select.packet A i).cfg (a t))

theorem init_value (i : ℕ) (C : RawCircuit) (dec : decode A i r=some (.initial a)) :
    Shore.rawTest (Shore.page A i) C.encode r =
      [if distinctB a then firstValue A i C a else true] := by
  rw [Shore.worker]
  exact congrArg (fun z => [z])
    (testTrialBits_valid (machine A).toTM (Select.packet A i).cfg
      (Shore.lengthBound A i) (Shore.span A i) (nativeTrialDecodeState (machine A))
      (read A i C) r (.initial a) dec)

theorem init_iff (same : (Shore.page A i).length=(Shore.page A j).length)
    (C : RawCircuit) (dec : decode A i r=some (.initial a)) :
    Shore.rawTest (Shore.page A i) C.encode r=Shore.rawTest (Shore.page A j) C.encode r ↔
      (distinctB a=true → firstValue A i C a=firstValue A j C a) := by
  have other : decode A j r=some (.initial a) := by
    unfold decode;rw [←(fields A same).1];exact dec
  rw [init_value A _ C dec,init_value A _ C other]
  cases distinctB a <;> simp

theorem init (same : (Shore.page A i).length=(Shore.page A j).length)
    (C : RawCircuit) (dec : decode A i r=some (.initial a)) (clean : ¬touches A i j a) :
    Shore.rawTest (Shore.page A i) C.encode r=Shore.rawTest (Shore.page A j) C.encode r := by
  apply (init_iff A same C dec).mpr
  intro _
  have h : read A i C = read A j C := by unfold read;rw [(fields A same).1]
  rw [firstValue,firstValue,h]
  exact congrArg₂ (fun m v => read A j C 0 m a v) (sameMeta A same) (same_values A clean)

end
end CoastlineQ.Own.Cube.Migrate
#print axioms CoastlineQ.Own.Cube.Migrate.origin
#print axioms CoastlineQ.Own.Cube.Migrate.init_iff
#print axioms CoastlineQ.Own.Cube.Migrate.init
