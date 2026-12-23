import PNP.SweepJob
import PNP.SweepTime

/-! A finite program implementing one transition of Complexitylib's `TM 1`.
There are three scans to read the old letters, followed by three scans to
execute the one transition selected by those same letters. -/
namespace PNP.Sweep
open Complexity PNP.TriangleSimulation

abbrev Action (Q : Type) := Q × (Fin 1 → Γw) × Γw × Dir3 × (Fin 1 → Dir3) × Dir3

inductive Job (Q : Type) where
  | readI (q : Q)
  | readW (q : Q) (i : Γ)
  | readO (q : Q) (i w : Γ)
  | editI (a : Action Q)
  | editW (a : Action Q)
  | editO (a : Action Q)
  deriving Fintype

namespace Job
variable {Q : Type}

def lane : Job Q → Lane
  | .readI _ | .editI _ => 0
  | .readW _ _ | .editW _ => 1
  | .readO _ _ _ | .editO _ => 2

def write : Job Q → Option Γ
  | .editW a => some (a.2.1 0).toΓ
  | .editO a => some a.2.2.1.toΓ
  | _ => none

def dir : Job Q → Dir3
  | .editI a => a.2.2.2.1
  | .editW a => a.2.2.2.2.1 0
  | .editO a => a.2.2.2.2.2
  | _ => .stay
end Job

variable (M : TM 1)

def beginJob (q : M.Q) : Option (Job M.Q) :=
  if q = M.qhalt then none else some (.readI q)

def continuation : Job M.Q → Γ → Option (Job M.Q)
  | .readI q, i => some (.readW q i)
  | .readW q i, w => some (.readO q i w)
  | .readO q i w, o => some (.editI (M.δ q i (fun _ => w) o))
  | .editI a, _ => some (.editW a)
  | .editW a, _ => some (.editO a)
  | .editO a, _ => beginJob M a.1

def plan : Plan (Job M.Q) :=
  ⟨beginJob M M.qstart,Job.lane,Job.write,Job.dir,continuation M⟩

def tracks {Q : Type} (c : Cfg 1 Q) (l : Lane) : Tape :=
  if l = 0 then c.input else if l = 1 then c.work 0 else c.output

def code (c : Cfg 1 M.Q) : Frame (Phase (Job M.Q)) Cell :=
  atOrigin (beginJob M c.state) (tracks c)

theorem init_correct (w : Word) : initial (machine (plan M)) w = code M (M.initCfg w) := by
  have hm : (fun i : ℕ => initCell (symbolAt w (i : ℤ))) = pack (tracks (M.initCfg w)) := by
    funext i l
    cases i with
    | zero => by_cases hl : l = 0 <;> simp [pack,tracks,Tape.init,initCell,symbolAt,hl]
    | succ j =>
      change initCell (symbolAt w (Int.ofNat (j+1))) l = _
      cases e : w[j]? with
      | none => by_cases hl : l = 0 <;> simp [pack,tracks,Tape.init,initCell,symbolAt,e,hl]
      | some b => cases b <;> by_cases hl : l = 0 <;>
          simp [pack,tracks,Tape.init,initCell,symbolAt,e,hl,Γ.ofBool]
  change Frame.mk (Phase.seek (beginJob M M.qstart)) 0
    (fun i : ℕ => initCell (symbolAt w (i : ℤ))) = _
  rw [hm]; rfl

theorem finish_correct (c : Cfg 1 M.Q) (h : M.halted c) :
    (orbit (advance (machine (plan M))) 2 (code M c)).pos = 0 ∧
      (machine (plan M)).result (orbit (advance (machine (plan M))) 2 (code M c)).q =
      some (decide (c.output.cells 1 = Γ.one)) := by
  have hb : beginJob M c.state = none := ite_eq_left h
  rw [code, hb]
  exact final_read (plan M) (tracks c)

/-- The semantic effect of the three edit jobs. -/
def editedAll {Q : Type} (t : Tracks) (a : Action Q) : Tracks :=
  let u := edited t 0 none (Job.dir (.editI a))
  let v := edited u 1 (Job.write (.editW a)) (Job.dir (.editW a))
  edited v 2 (Job.write (.editO a)) (Job.dir (.editO a))

def action (c : Cfg 1 M.Q) : Action M.Q :=
  M.δ c.state c.input.read (fun _ => (c.work 0).read) c.output.read

theorem update_correct {c c' : Cfg 1 M.Q} (h : M.step c = some c') :
    (action M c).1 = c'.state ∧ editedAll (tracks c) (action M c) = tracks c' := by
  have hne := TM.state_ne_qhalt_of_step h
  have sameWork : (fun i => (c.work i).read) = (fun _ => (c.work 0).read) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  simp only [TM.step,ite_eq_right hne,sameWork,Option.some.injEq] at h
  subst c'
  refine ⟨rfl,?_⟩
  funext l
  have cases3 : l = 0 ∨ l = 1 ∨ l = 2 := by
    have hl : l.val < 3 := l.isLt
    rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 by omega) with a | a | a
    · exact .inl (Fin.ext a)
    · exact .inr (.inl (Fin.ext a))
    · exact .inr (.inr (Fin.ext a))
  rcases cases3 with rfl | rfl | rfl <;>
    simp [editedAll, edited, edit, tracks, Job.write, Job.dir, action, Tape.writeAndMove]

end PNP.Sweep
