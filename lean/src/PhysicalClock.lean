import SelfClock
import EchoCode

/-! # Lift the active feedback process to legal tables and an actual ledger

`rack` is a coordinate chart for the proof only. `execute` does not see
it or a prescribed initial color. The two checked return pools have
separate roles. In the physical example, the carrier orbit has no hit
at the stationary repair prefix, even during intermediate contacts.
-/
namespace PhysicalClock
open SelfClock CheckedCursor TrueFlag TwoCopies TwinSheet Geometry
open scoped Classical
noncomputable section
variable {W : Type}

abbrev Rack := Pairing × Pairing × Pairing × Pairing

def page (P : Pairing) (b : Bool) := if b then P else mate P

def rack (P : Pairing) (x : Four) : Rack :=
  (page P x.1,page P x.2.1,page P x.2.2.1,page P x.2.2.2)

def flags (H : Archive) (p : Rack) : Four :=
  (report H p.1,report H p.2.1,report H p.2.2.1,report H p.2.2.2)

def execute (H : Archive) (R : W → Prop) (w : W) (s : Rack × List W) : Rack × List W :=
  let z := s.1
  let g := report H z.2.1 || report H z.2.2.1 || hit R s.2
  ((z.2.1,z.2.2.1,z.2.2.2,drive z.1 g), if g then s.2 else s.2++[w])

theorem retains (H : Archive) (R : W → Prop) (w : W) (s : Rack × List W) :
    s.2 <+: (execute H R w s).2 := by
  simp only [execute];split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

variable {P : Pairing} {H : Archive}

theorem reads (mem : holds H P) (start : report H P=true) (b : Bool) :
    report H (page P b)=b := by cases b <;> simp [page,rechecked mem,start]

theorem reads_four (mem : holds H P) (start : report H P=true) (x : Four) :
    flags H (rack P x)=x := by simp [flags,rack,reads mem start]

theorem shift (on : showAt P center=true) (a b : Bool) :
    drive (page P a) b = page P (a ^^ b) := by
  have other : showAt (mate P) center=true := (stays P cut (allowed center) center).trans on
  cases a <;> cases b <;> simp [page,moves on,moves other,TwoCopies.twice]

theorem one (mem : holds H P) (start : report H P=true) (on : showAt P center=true)
    (R : W → Prop) (w : W) (x : Four) (s : List W) :
    let y := execute H R w (rack P x,s)
    let z := advance (decide (R w)) (x,hit R s)
    y.1=rack P z.1 ∧ hit R y.2=z.2 := by
  dsimp only [execute,rack,advance,tick,flag,move]
  simp only [reads mem start,shift on]
  refine ⟨trivial,?_⟩
  cases e : x.2.1 || x.2.2.1 || hit R s
  · simp [hit]
  · simp

theorem many (mem : holds H P) (start : report H P=true) (on : showAt P center=true)
    (R : W → Prop) (w : W) (x : Four) (s : List W) (n : ℕ) :
    let y := (execute H R w)^[n] (rack P x,s)
    let z := (advance (decide (R w)))^[n] (x,hit R s)
    y.1=rack P z.1 ∧ hit R y.2=z.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    let y := (execute H R w)^[n] (rack P x,s)
    let z := (advance (decide (R w)))^[n] (x,hit R s)
    have py : y=(rack P z.1,y.2) := Prod.ext ih.1 rfl
    have pz : z=(z.1,hit R y.2) := Prod.ext rfl ih.2.symm
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (execute H R w y).1 = rack P (advance (decide (R w)) z).1 ∧
      hit R (execute H R w y).2 = (advance (decide (R w)) z).2
    rw [py,pz]
    exact one mem start on R w z.1 y.2

/-- Physical conclusion: the four tables themselves return on no gain;
on a genuine gain the four reread flags differ at exactly one coordinate. -/
theorem result (mem : holds H P) (start : report H P=true) (on : showAt P center=true)
    (R : W → Prop) (w : W) (x : Four) (s : List W) :
    let y := (execute H R w)^[120] (rack P x,s)
    if R w ∧ ∀ v ∈ s, ¬R v then diff x (flags H y.1)=1 else y.1=rack P x := by
  have run := many mem start on R w x s 120
  have e := (SelfClock.echo x (hit R s) (decide (R w))).2
  have iff : hit R s=false ∧ decide (R w)=true ↔ R w ∧ ∀ v ∈ s, ¬ R v := by
    rw [and_comm];simp [hit]
  dsimp only
  rw [run.1,reads_four mem start]
  split
  · rename_i h;rw [ite_eq_left (iff.mpr h)] at e;exact e
  · rename_i h;rw [ite_eq_right (mt iff.mp h)] at e;rw [e]
end
end PhysicalClock
