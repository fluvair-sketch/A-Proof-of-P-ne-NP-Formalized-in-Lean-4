import PhysicalClock
import DoubleCheck
import RepairLocus

/-! # Two readings of one verified pool: a physical statement

Each offer is verified at the original predicate. Its value can depend
on all preceding operations. The list is a description of the realized
execution, not data required at startup. No old receipt is discarded.
-/
namespace DoubleLedger
open PhysicalClock CheckedCursor SelfClock TrueFlag TwinSheet Geometry
open scoped Classical
noncomputable section
variable {W : Type}

abbrev StateW (W : Type) := Rack × List W

def pool (H : Archive) (R : W → Prop) (z : Rack) (s : List W) :=
  report H z.2.1 || report H z.2.2.1 || hit R s

def post (s : List W) (w : W) (b : Bool) := if b then s else s++[w]

def round (H : Archive) (R : W → Prop) (u : StateW W) (w : W) : StateW W :=
  let x := u.1
  let b := pool H R x u.2
  let z := drive x.1 b
  let s := post u.2 w b
  ((x.2.1,x.2.2.1,x.2.2.2,drive z (!(pool H R x s))),s)

theorem no_erase (H : Archive) (R : W → Prop) (u : StateW W) (w : W) :
    u.2 <+: (round H R u w).2 := by
  simp only [round,post];split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

theorem retains (H : Archive) (R : W → Prop) (u : StateW W) (a : List W) :
    u.2 <+: (a.foldl (round H R) u).2 := by
  induction a generalizing u with
  | nil => exact List.prefix_rfl
  | cons w a ih => exact (no_erase _ _ _ w).trans (ih _)

variable {P : Pairing} {H : Archive}

theorem tick (mem : holds H P) (start : report H P=true) (on : showAt P center=true)
    (R : W → Prop) (w : W) (x : Four) (s : List W) :
    let y := round H R (rack P x,s) w
    let z := DoubleCheck.turn (x,hit R s) (decide (R w))
    y.1=rack P z.1 ∧ hit R y.2=z.2 := by
  have obs (t : List W) : pool H R (rack P x) t = flag (hit R t) x := by
    simp [pool,rack,reads mem start,flag]
  have updated : hit R (post s w (flag (hit R s) x)) =
      DoubleCheck.update (x,hit R s) (decide (R w)) := by
    simp only [post,DoubleCheck.update]
    cases flag (hit R s) x <;> simp [hit]
  dsimp only [round]
  rw [obs,obs,updated]
  refine ⟨?_,rfl⟩
  simp only [rack,DoubleCheck.turn,DoubleCheck.command,move,PhysicalClock.shift on,Bool.xor_assoc]

theorem ledger (mem : holds H P) (start : report H P=true) (on : showAt P center=true)
    (R : W → Prop) (x : Four) (s a : List W) :
    let y := a.foldl (round H R) (rack P x,s)
    let z := (a.map (fun w => decide (R w))).foldl DoubleCheck.turn (x,hit R s)
    y.1=rack P z.1 ∧ hit R y.2=z.2 := by
  induction a generalizing x s with
  | nil => exact ⟨rfl,rfl⟩
  | cons w a ih =>
    let y := round H R (rack P x,s) w
    let z := DoubleCheck.turn (x,hit R s) (decide (R w))
    have h := tick mem start on R w x s
    have fy : y=(rack P z.1,y.2) := Prod.ext h.1 rfl
    have fz : z=(z.1,hit R y.2) := Prod.ext rfl h.2.symm
    change (a.foldl (round H R) y).1 = rack P ((a.map (fun v => decide (R v))).foldl DoubleCheck.turn z).1 ∧
      hit R (a.foldl (round H R) y).2 = ((a.map (fun v => decide (R v))).foldl DoubleCheck.turn z).2
    rw [fy,fz];exact ih _ _

/-- This is about the ACTUAL new evidence in the ledger. It is not a
claim that all future unsubmitted candidates will be available. -/
theorem lap (mem : holds H P) (start : report H P=true) (on : showAt P center=true)
    (R : W → Prop) (x : Four) (s a : List W) (m : ℕ) (len : a.length=8*m) :
    let y := a.foldl (round H R) (rack P x,s)
    (hit R y.2=hit R s ∧ y.1=rack P x) ∨
      (hit R s=false ∧ hit R y.2=true ∧ diff (flags H y.1) x=1) := by
  have run := ledger mem start on R x s a
  have final := DoubleCheck.exact_lap (a.map (fun w => decide (R w))) m
    (by rw [List.length_map,len]) (x,hit R s)
  dsimp only
  rw [run.1,run.2,reads_four mem start]
  rcases final with ⟨p,q⟩ | ⟨p,q,d⟩
  · exact Or.inl ⟨p,congrArg (rack P) q⟩
  · exact Or.inr ⟨p,q,d⟩
end
end DoubleLedger
