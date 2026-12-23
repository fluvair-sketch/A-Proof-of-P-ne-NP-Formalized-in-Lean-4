import ThirdRun
import Mathlib.Data.Fintype.Sum

/-! Prepend a real read-only round trip to any deterministic machine.
All heads travel together. The work/output tapes stay blank and are
restored at the marker. Two final moves put the state at the original
entry, including the case of an empty input or a halted initial state. -/
namespace Elevator.Third.Walk
open Complexity
variable {n : ℕ}
abbrev Phase (M : TM n) := Fin 3 ⊕ M.Q
def plan (M : TM n) (k : Fin 3) (a : Γ) : Phase M × Bool :=
  if k=0 then
    if a=Γ.blank then (.inl 1,false) else (.inl 0,true)
  else if k=1 then
    if a=Γ.start then (.inl 2,true) else (.inl 1,false)
  else (.inr M.qstart,false)

def turn (right : Bool) (s : Γ) : Dir3 :=
  if right=true ∨ s=Γ.start then Dir3.right else Dir3.left

def wrap (M : TM n) : TM n where
  Q := Phase M
  qstart := .inl 0
  qhalt := .inr M.qhalt
  δ := fun q a w o => match q with
    | .inl k =>
      let f := plan M k a
      (f.1,fun _ => Γw.blank,Γw.blank,turn f.2 a,fun i => turn f.2 (w i),turn f.2 o)
    | .inr r =>
      let f := M.δ r a w o
      (.inr f.1, f.2)
  δ_right_of_start := by
    rintro (k|r) a w o
    · exact ⟨fun h => ite_eq_left (Or.inr h),fun _ h => ite_eq_left (Or.inr h),
        fun h => ite_eq_left (Or.inr h)⟩
    · exact M.δ_right_of_start r a w o

def slide (t : Tape) (j : ℕ) : Tape := ⟨j,t.cells⟩
def empty (j : ℕ) := slide (Tape.init []) j
def board (x : Bits) (j : ℕ) := slide (Tape.init (x.map Γ.ofBool)) j
def place (M : TM n) (x : Bits) (q : Phase M) (j : ℕ) : Cfg n (wrap M).Q :=
  ⟨q,board x j,fun _ => empty j,empty j⟩
def jump (j : ℕ) (r : Bool) := if r then j+1 else j-1

theorem stationary (j : ℕ) : (empty j).write Γ.blank=empty j := by
  cases j with
  | zero => rfl
  | succ i =>
    apply Tape.ext
    · exact Tape.write_head _ _
    · funext k
      rw [Tape.write,ite_eq_right (show (empty (i+1)).head≠0 from Nat.succ_ne_zero _)]
      change Function.update (Tape.init []).cells (i+1) Γ.blank k=(Tape.init []).cells k
      by_cases h : k=i+1
      · subst k;rw [Function.update_self,Tape.init_nil_cells_succ]
      · exact Function.update_of_ne h _ _

theorem not_marker (x : Bits) {j : ℕ} (gt : 0<j) : tape x j≠Γ.start := by
  cases j with
  | zero => omega
  | succ i =>
    rw [tape,Tape.init_cells_succ,List.getElem?_map]
    cases e : x[i]? with
    | none => decide
    | some z => exact Γ.ofBool_ne_start z

theorem travel (x : Bits) (j : ℕ) (d : Bool) (back : d=false → 0<j) :
    (board x j).move (turn d (tape x j))=board x (jump j d) := by
  cases d with
  | true => rw [turn,ite_eq_left (Or.inl rfl)];rfl
  | false =>
    have h := not_marker x (back rfl)
    rw [turn,ite_eq_right (show ¬(false=true ∨ tape x j=Γ.start) by simp [h])];rfl

theorem travel_blank (j : ℕ) (d : Bool) (back : d=false → 0<j) :
    (empty j).writeAndMove Γ.blank (turn d (empty j).read)=empty (jump j d) := by
  rw [Tape.writeAndMove,stationary]
  exact travel [] j d back

variable (M : TM n) (x : Bits)
theorem move (i : Fin 3) (j : ℕ) {d : Bool} {q : Phase M}
    (p : plan M i (tape x j)=(q,d)) (back : d=false → 0<j) :
    (wrap M).step (place M x (.inl i) j)=some (place M x q (jump j d)) := by
  rw [TM.step,ite_eq_right (show (place M x (.inl i) j).state≠(wrap M).qhalt by
    change (Sum.inl i : Phase M) ≠ Sum.inr M.qhalt;intro e;cases e)]
  apply congrArg some
  refine Cfg.ext ?_ ?_ ?_ ?_
  · exact congrArg Prod.fst p
  · change (board x j).move (turn (plan M i (tape x j)).2 (tape x j))=_
    rw [p];exact travel x j d back
  · funext l
    change (empty j).writeAndMove Γ.blank (turn (plan M i (tape x j)).2 (empty j).read)=_
    rw [p];exact travel_blank j d back
  · change (empty j).writeAndMove Γ.blank (turn (plan M i (tape x j)).2 (empty j).read)=_
    rw [p];exact travel_blank j d back

theorem nonblank {j : ℕ} (le : j≤x.length) : tape x j≠Γ.blank := by
  cases j with
  | zero => exact (by decide : Γ.start ≠ Γ.blank)
  | succ i =>
    rw [tape,Tape.init_cells_succ,List.getElem?_map,List.getElem?_eq_getElem le]
    exact Γ.ofBool_ne_blank _

theorem forward {j : ℕ} (le : j≤x.length+1) :
    (wrap M).reachesIn j ((wrap M).initCfg x) (place M x (.inl 0) j) := by
  induction j with
  | zero => exact .zero
  | succ j ih =>
    apply TM.reachesIn_snoc (ih (by omega))
    exact move M x 0 j (d:=true) (q:=.inl 0)
      (by simp [plan,nonblank x (Nat.le_of_succ_le_succ le)]) (by simp)

theorem back (j : ℕ) :
    (wrap M).reachesIn (j+2) (place M x (.inl 1) j) (place M x (.inr M.qstart) 0) := by
  induction j with
  | zero =>
    have s : (wrap M).step (place M x (.inl 1) 0)=some (place M x (.inl 2) 1) :=
      move M x 1 0 (d:=true) (q:=.inl 2) rfl (by decide)
    have t : (wrap M).step (place M x (.inl 2) 1)=some (place M x (.inr M.qstart) 0) :=
      move M x 2 1 (d:=false) (q:=.inr M.qstart) rfl (by decide)
    exact .step s (.step t .zero)
  | succ j ih =>
    have t : (wrap M).step (place M x (.inl 1) (j+1))=some (place M x (.inl 1) j) :=
      move M x 1 (j+1) (d:=false) (q:=.inl 1)
        (by simp [plan,not_marker x (Nat.succ_pos j)]) (fun _ => Nat.succ_pos _)
    exact .step t ih

theorem walk :
    (wrap M).reachesIn (2*x.length+4) ((wrap M).initCfg x) (place M x (.inr M.qstart) 0) := by
  have emptyEnd : tape x (x.length+1)=Γ.blank := by
    rw [tape,Tape.init_cells_succ,List.getElem?_map,List.getElem?_eq_none le_rfl];rfl
  have turnAround : (wrap M).step (place M x (.inl 0) (x.length+1))=
      some (place M x (.inl 1) x.length) :=
    move M x 0 (x.length+1) (d:=false) (q:=.inl 1)
      (by simp [plan,emptyEnd]) (fun _ => Nat.succ_pos _)
  have run := (wrap M).reachesIn_trans (forward M x le_rfl) (.step turnAround (back M x x.length))
  rwa [show x.length+1+(x.length+2+1)=2*x.length+4 by omega] at run

end Elevator.Third.Walk
#print axioms Elevator.Third.Walk.walk
