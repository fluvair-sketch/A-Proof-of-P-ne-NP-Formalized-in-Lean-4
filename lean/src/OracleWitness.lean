import Complexitylib.Models.TuringMachine.Oracle
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum

/-! An ordinary fixed-prefix verifier on the pinned oracle machine model.
Only the finite control depends on p. Query tape construction and the
one-bit verdict are both charged, even on the empty word. -/
namespace BarrierRoundTrip.OracleWitness
open Complexity

inductive Control (n : ℕ) where
  | boot
  | send (i : Fin (n+1))
  | copy
  | ask
  | verdict (b : Bool)
  | stop
  deriving DecidableEq, Fintype

private abbrev Cmd (n : ℕ) := OracleLocalTransition 0 (Control n)

private def act {n : ℕ} (s : Control n) (ins : Dir3 := .stay)
    (sym : Γw := .blank) (move : Dir3 := .stay)
    (out : Γw := .blank) (outMove : Dir3 := .stay) : Cmd n where
  nextState := s
  inputDir := ins
  queryWrite := sym
  queryDir := move
  outputWrite := out
  outputDir := outMove
  workWrites := Fin.elim0
  workDirs := Fin.elim0

private def raw (p : List Bool) (s : Control p.length) (a : Γ) : Cmd p.length :=
  match s with
  | .boot => act (.send 0) .right .blank .right .blank .right
  | .send i =>
      if h : i.val < p.length then
        act (.send ⟨i.val+1,Nat.succ_lt_succ h⟩) .stay (.ofBool p[i.val]) .right
      else act .copy
  | .copy => match a with
      | .zero => act .copy .right .zero .right
      | .one  => act .copy .right .one .right
      | _ => act .ask
  | .verdict b => act .stop .stay .blank .stay (.ofBool b) .right
  | _ => act .stop

private def route {n : ℕ} : Control n → Option (Control n × Control n)
  | .ask => some (.verdict true, .verdict false)
  | _ => none

private def guardHead (a : Γ) (d : Dir3) := if a = Γ.start then Dir3.right else d

def machine (p : List Bool) : OracleTM 0 where
  Q := Control p.length
  qstart := .boot
  qhalt := .stop
  queryTransition := route
  localTransition := fun s a b _ c =>
    let d := raw p s a
    {d with inputDir := guardHead a d.inputDir
            queryDir := guardHead b d.queryDir
            outputDir := guardHead c d.outputDir}
  localTransition_right_of_start := by
    intro s a b w c
    refine ⟨?_,?_,?_,?_⟩
    · intro h; simp [guardHead,h]
    · intro h; simp [guardHead,h]
    · intro i; exact Fin.elim0 i
    · intro h; simp [guardHead,h]

private def dataAt (u : List Bool) (i : ℕ) : Tape :=
  {Tape.init (u.map Γ.ofBool) with head := i+1}

private def endAt (u : List Bool) : Tape := dataAt u u.length

private theorem blank (u : List Bool) : (endAt u).read = Γ.blank :=
  Tape.init_ofBool_cells_ge u u.length le_rfl

private theorem keep (u : List Bool) :
    (endAt u).writeAndMove Γ.blank .stay = endAt u := by
  apply Tape.ext
  · exact Tape.write_head _ _
  · change ((endAt u).write Γ.blank).cells = _
    have ne : (endAt u).head ≠ 0 := Nat.succ_ne_zero _
    rw [Tape.write,ite_eq_right ne]
    change Function.update (endAt u).cells (endAt u).head Γ.blank = _
    rw [← blank u]
    exact Function.update_eq_self _ _

private theorem append_bit (u : List Bool) (b : Bool) :
    (endAt u).writeAndMove (Γw.ofBool b).toΓ .right = endAt (u ++ [b]) := by
  rw [Γw.ofBool_toΓ]
  apply Tape.ext
  · change ((endAt u).write (Γ.ofBool b)).head + 1 = (u ++ [b]).length + 1
    rw [Tape.write_head,List.length_append]
    rfl
  · rw [Tape.writeAndMove,Tape.move_cells,Tape.write,
      ite_eq_right (show (endAt u).head ≠ 0 from Nat.succ_ne_zero _)]
    change Function.update (Tape.init (u.map Γ.ofBool)).cells (u.length+1) (Γ.ofBool b) =
      (Tape.init ((u ++ [b]).map Γ.ofBool)).cells
    funext j
    cases j with
    | zero => rw [Function.update_of_ne (by omega),Tape.init_cells_zero,Tape.init_cells_zero]
    | succ j =>
      rcases Nat.lt_trichotomy j u.length with low|eq|high
      · rw [Function.update_of_ne (by omega),Tape.init_ofBool_cells_lt _ _ low,
          Tape.init_ofBool_cells_lt _ _ (by simp; omega),List.getElem_append_left low]
      · subst j
        rw [Function.update_self,Tape.init_ofBool_cells_lt _ _ (by simp),
          List.getElem_append_right le_rfl]
        simp
      · rw [Function.update_of_ne (by omega),Tape.init_ofBool_cells_ge _ _ high.le,
          Tape.init_ofBool_cells_ge _ _ (by simp; omega)]

private theorem query (u : List Bool) : (endAt u).oracleQuery = u := by
  change List.ofFn (fun i : Fin u.length =>
    match (Tape.init (u.map Γ.ofBool)).cells (i.val + 1) with
    | Γ.one => true | _ => false) = u
  refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_getElem (xs:=u))
  funext i
  rw [Tape.init_ofBool_cells_lt _ _ i.isLt]
  cases u[i.val] <;> rfl

private def cfg {n : ℕ} (s : Control n) (x y z : Tape) : OracleCfg 0 (Control n) :=
  ⟨s,x,y,fun _ => Tape.init [],z⟩

private def stage {n : ℕ} (s : Control n) (w : List Bool) (i : ℕ) (u : List Bool) :=
  cfg s (dataAt w i) (endAt u) (endAt [])

private theorem idle {Q : Type} {s : Q} {x y z : Tape} {a b : Fin 0 → Tape} :
    some (OracleCfg.mk s x y a z) = some (OracleCfg.mk s x y b z) := by
  rw [show a=b by funext i; exact Fin.elim0 i]

private theorem first (p w : List Bool) (A : BooleanOracle) :
    (machine p).step A ((machine p).initCfg w) = some (stage (.send 0) w 0 []) := by
  exact idle

private theorem local_step (p w : List Bool) (A : BooleanOracle) (s : Control p.length)
    (i : ℕ) (u : List Bool) (go : s ≠ .stop) (localOnly : route s = none) :
    let d := raw p s (dataAt w i).read
    (machine p).step A (stage s w i u) = some (cfg d.nextState
      ((dataAt w i).move d.inputDir)
      ((endAt u).writeAndMove d.queryWrite.toΓ d.queryDir)
      ((endAt []).writeAndMove d.outputWrite.toΓ d.outputDir)) := by
  have input : (dataAt w i).read ≠ Γ.start := Tape.init_ofBool_cells_ne_start w (i+1) (by omega)
  have clear (v : List Bool) : (endAt v).read ≠ Γ.start := by rw [blank]; decide
  simp only [OracleTM.step,machine,stage,cfg,go,ite_false,localOnly,guardHead,
    ite_eq_right input,ite_eq_right (clear u),ite_eq_right (clear [])]
  exact idle

private theorem blank_symbol : Γw.blank.toΓ = Γ.blank := rfl

private theorem send_one (p w : List Bool) (A : BooleanOracle) (i : ℕ) (h : i < p.length) :
    (machine p).step A (stage (.send ⟨i,by omega⟩) w 0 (p.take i)) =
      some (stage (.send ⟨i+1,by omega⟩) w 0 (p.take (i+1))) := by
  rw [local_step _ _ _ _ _ _ (by intro e; cases e) rfl, List.take_succ_eq_append_getElem h]
  simp only [raw,h,dite_true,act,blank_symbol,keep,stage,append_bit]
  rfl

private theorem begin_copy (p w : List Bool) (A : BooleanOracle) :
    (machine p).step A (stage (.send ⟨p.length,by omega⟩) w 0 p) =
      some (stage .copy w 0 p) := by
  rw [local_step _ _ _ _ _ _ (by intro e; cases e) rfl]
  simp only [raw,Nat.lt_irrefl,dite_false,act,Γw.toΓ,keep,stage]
  rfl

private theorem copy_one (p w : List Bool) (A : BooleanOracle) (i : ℕ) (h : i < w.length) :
    (machine p).step A (stage .copy w i (p ++ w.take i)) =
      some (stage .copy w (i+1) (p ++ w.take (i+1))) := by
  have read : (dataAt w i).read = Γ.ofBool w[i] := Tape.init_ofBool_cells_lt w i h
  rw [local_step _ _ _ _ _ _ (by intro e; cases e) rfl, read,
    List.take_succ_eq_append_getElem h, ← List.append_assoc]
  have emit : raw p .copy (Γ.ofBool w[i]) =
      act .copy .right (.ofBool w[i]) .right := by cases w[i] <;> rfl
  rw [emit]
  simp only [act,blank_symbol,keep,stage,append_bit]
  rfl

private def last (p w : List Bool) (A : BooleanOracle) :=
  cfg (Control.stop (n:=p.length)) (endAt w) (endAt (p++w)) (endAt [A (p++w)])

private theorem finish (p w : List Bool) (A : BooleanOracle) :
    (machine p).reachesIn A 3 (stage .copy w w.length (p++w)) (last p w A) := by
  refine .step (middle:=stage .ask w w.length (p++w)) ?_
    (.step (middle:=stage (.verdict (A (p++w))) w w.length (p++w)) ?_ (.step ?_ .zero))
  · rw [local_step _ _ _ _ _ _ (by intro e; cases e) rfl]
    rw [show (dataAt w w.length).read = Γ.blank from blank _]
    simp only [raw,act,Γw.toΓ,keep,stage]
    rfl
  · cases answer : A (p++w) with
    | false =>
      exact OracleTM.step_query_false (by intro e; cases e) rfl
        (show A (endAt (p++w)).oracleQuery = false by rw [query,answer])
    | true =>
      exact OracleTM.step_query_true (by intro e; cases e) rfl
        (show A (endAt (p++w)).oracleQuery = true by rw [query,answer])
  · rw [local_step _ _ _ _ _ _ (by intro e; cases e) rfl]
    simp only [raw,act,blank_symbol,keep,last,append_bit]
    rfl

private theorem copy_run (p w : List Bool) (A : BooleanOracle) (k i : ℕ) (h : i+k=w.length) :
    (machine p).reachesIn A (k+3) (stage .copy w i (p++w.take i)) (last p w A) := by
  induction k generalizing i with
  | zero => rw [show i=w.length by omega,List.take_length]; exact finish p w A
  | succ k ih =>
    rw [show k.succ+3=k+3+1 by omega]
    exact .step (copy_one p w A i (by omega)) (ih (i+1) (by omega))

private theorem prefix_run (p w : List Bool) (A : BooleanOracle) (k i : ℕ) (h : i+k=p.length) :
    (machine p).reachesIn A (w.length+k+4)
      (stage (.send ⟨i,by omega⟩) w 0 (p.take i)) (last p w A) := by
  induction k generalizing i with
  | zero =>
    change i = p.length at h
    subst i
    have run := copy_run p w A w.length 0 (by omega)
    simp only [List.take_zero,List.append_nil] at run
    rw [List.take_length]
    exact .step (begin_copy p w A) run
  | succ k ih =>
    rw [show w.length+k.succ+4=w.length+k+4+1 by omega]
    exact .step (send_one p w A i (by omega)) (ih (i+1) (by omega))

theorem decides (p : List Bool) (A : BooleanOracle) :
    (machine p).DecidesInTime A {w : List Bool | A (p ++ w) = true}
      (fun n => n + (p.length + 5)) := by
  intro w
  have run := prefix_run p w A p.length 0 (by omega)
  rw [List.take_zero] at run
  refine ⟨last p w A,w.length+p.length+4+1,by dsimp; omega,.step (first p w A) run,rfl,?_⟩
  have read : (last p w A).output.cells 1 = Γ.ofBool (A (p++w)) :=
    Tape.init_ofBool_cells_lt [A (p++w)] 0 (by simp)
  rw [read]
  change (A (p++w) = true → _) ∧ (¬ A (p++w) = true → _)
  cases A (p++w) <;> simp [Γ.ofBool]

theorem exists_machine (p : List Bool) :
    ∃ V : OracleTM 0, ∃ c : ℕ, ∀ A : BooleanOracle,
      V.DecidesInTime A {w : List Bool | A (p ++ w) = true} (fun n => n + c) :=
  ⟨machine p,p.length+5,decides p⟩

end BarrierRoundTrip.OracleWitness

#print axioms BarrierRoundTrip.OracleWitness.decides
#print axioms BarrierRoundTrip.OracleWitness.exists_machine
