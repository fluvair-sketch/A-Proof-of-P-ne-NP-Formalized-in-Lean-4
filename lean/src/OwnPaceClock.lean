import OwnReset
import Complexitylib.Models.TuringMachine.UTM.ClockConstructible
import Complexitylib.Models.TuringMachine.UTM.Diagonal
import Complexitylib.Models.TuringMachine.Lift

/-! Prepare a unary clock with exactly the same running time at equal
lengths. Replacing ONE by ZERO is local to the clock's input reads.
The input tape itself and all the decision tapes remain intact. -/
namespace CoastlineQ.Own.Pace
open Complexity Complexity.TM
open scoped Classical
noncomputable section

def mask : Γ → Γ
  | .one => .zero
  | s => s

abbrev raw (x : List Bool) := Tape.init (x.map Γ.ofBool)
abbrev ready (x : List Bool) := (raw x).move .right
abbrev parked := (Tape.init []).move .right

theorem masked_cells (x : List Bool) (m : ℕ) :
    mask ((raw x).cells m)=(raw (List.replicate x.length false)).cells m := by
  cases m with
  | zero => rfl
  | succ m =>
    by_cases l : m<x.length
    · have t : m<(List.replicate x.length false).length := by simpa
      unfold raw
      rw [Tape.init_ofBool_cells_lt _ _ l,Tape.init_ofBool_cells_lt _ _ t,List.getElem_replicate]
      cases x[m] <;> rfl
    unfold raw
    rw [Tape.init_ofBool_cells_ge _ _ (Nat.le_of_not_gt l),
      Tape.init_ofBool_cells_ge _ _ (by simpa using Nat.le_of_not_gt l)]
    rfl

def blind (C : TM 8) : TM 8 where
  Q := C.Q
  qstart := C.qstart
  qhalt := C.qhalt
  δ q i w o := C.δ q (mask i) w o
  δ_right_of_start := by
    intro q i w o
    obtain ⟨a,b,c⟩ := C.δ_right_of_start q (mask i) w o
    exact ⟨fun e => a (by rw [e]; rfl),b,c⟩

variable (C : TM 8)
def restore (x : List Bool) (c : Cfg 8 C.Q) : Cfg 8 (blind C).Q :=
  ⟨c.state,{raw x with head:=c.input.head},c.work,c.output⟩

theorem restore_run (x : List Bool) {a b : Cfg 8 C.Q} {s : ℕ}
    (r : C.reachesIn s a b) (fit : a.input.cells=(raw (List.replicate x.length false)).cells) :
    (blind C).reachesIn s (restore C x a) (restore C x b) := by
  induction r with
  | zero => exact .zero
  | @step a u b n h _ ih =>
    have go := C.state_ne_qhalt_of_step h
    rw [TM.step,ite_eq_right go] at h
    obtain rfl := (Option.some.inj h).symm
    refine .step ?_ (ih ((Tape.move_cells _ _).trans fit))
    have read : mask ({raw x with head:=a.input.head} : Tape).read=a.input.read := by
      rw [Tape.read,Tape.read,fit]
      exact masked_cells x _
    simp only [TM.step,blind,restore,ite_eq_right go,read]
    congr 2
    apply Tape.ext
    · change (({raw x with head:=a.input.head} : Tape).move
        (C.δ a.state a.input.read (fun r => (a.work r).read) a.output.read).2.2.2.1).head =
        (a.input.move (C.δ a.state a.input.read (fun r => (a.work r).read) a.output.read).2.2.2.1).head
      cases (C.δ a.state a.input.read (fun r => (a.work r).read) a.output.read).2.2.2.1 <;> rfl
    exact Tape.move_cells _ _

/-- The ordinary splice from an already halted state takes the
initial marker step on all tapes. -/
def boot : TM 9 where
  Q := Unit
  qstart := ()
  qhalt := ()
  δ _ i w o := ((),fun j => readBackWrite (w j),readBackWrite o,
    idleDir i,fun j => idleDir (w j),idleDir o)
  δ_right_of_start := fun _ _ _ _ =>
    ⟨idleDir_right_of_start,fun _ => idleDir_right_of_start,idleDir_right_of_start⟩

variable (j : ℕ)

def producer : TM (9+j) := (seqTM boot (blind C).retargetOutput).liftTM j

abbrev fuel (j : ℕ) : Fin (9+j) := Fin.castAdd j (6 : Fin 9)
abbrev bank {j : ℕ} (r : Fin j) : Fin (9+j) := Fin.natAdd 9 r

structure Load (x : List Bool) (g : ℕ) (w : Fin (9+j) → Tape) (i o : Tape) : Prop where
  input : i=ready x
  output : o=parked
  clock : w (fuel j)=regTape g
  empty : ∀ r : Fin j, w (bank r)=parked

theorem prepare {D : ℕ} {g : ℕ → ℕ} (clock : ClockWitness C D g) (n : ℕ) :
    ∃ s≤1+D*(g n+n+1), ∀ x : List Bool, x.length=n →
      ∃ c, (producer C j).reachesIn s ((producer C j).initCfg x) c ∧
        (producer C j).halted c ∧ Load j x (g n) c.work c.input c.output := by
  let z := List.replicate n false
  have len : z.length=n := List.length_replicate ..
  have ok := clock z (fun _ => parked) (fun _ => ⟨le_rfl,by decide⟩) rfl rfl
  obtain ⟨f,s,le,path,h,post⟩ := ok (ready z) (fun _ => parked) parked
    ⟨rfl,rfl,rfl,rfl,rfl,Tape.init_nil_cells_ne_start⟩
  rw [len] at le post
  refine ⟨1+s,Nat.add_le_add_left le _,fun x e => ?_⟩
  have shifted := restore_run C x path (by rw [e];rfl)
  have clocked := (blind C).retargetOutput_reachesIn_retargetCfg_frame shifted
  let R := seqTM boot (blind C).retargetOutput
  let b := phase2Wrap boot (blind C).retargetOutput ((blind C).retargetCfg (restore C x f))
  have r : R.reachesIn (1+s) (R.initCfg x) b := by
    apply seqTM_reachesIn_of_reachesIn boot (blind C).retargetOutput
      (show boot.reachesIn 0 (boot.initCfg x) (boot.initCfg x) from .zero) rfl
    have e0 : (blind C).retargetCfg (restore C x ⟨C.qstart,ready z,fun _ => parked,parked⟩) =
        (⟨(blind C).retargetOutput.qstart,ready x,fun _ => parked,parked⟩ : Cfg 9 (blind C).Q) := by
      refine Cfg.ext rfl rfl ?_ rfl
      funext i
      simp only [retargetCfg,restore]
      split <;> rfl
    rw [e0] at clocked
    exact clocked
  have t := R.liftTM_reachesIn_initCfg_of_pos j x (by omega) r
  refine ⟨_,t,congrArg Sum.inr (show f.state=C.qhalt from h),?_,rfl,?_,?_⟩
  · change {raw x with head:=f.input.head}=ready x
    rw [post.2.1]
    rfl
  · rw [R.liftCfg_work_lt j b (fuel j) (by change 6<9;decide)]
    exact post.2.2.2.1
  intro i
  apply R.liftCfg_work_ge
  change 9≤9+i.val
  omega

end
end CoastlineQ.Own.Pace
#print axioms CoastlineQ.Own.Pace.prepare
