import ContactJoint
import Complexitylib.Models.TuringMachine.OutputSemantics

/-! Observation of a completely arbitrary ordinary multi-tape machine,
without imposing a copy-first schedule. At t the internal state includes
the head location, before the symbol for action t is consumed.
Synchronization below adapts the same-except-input argument of
Samuel Schlesinger, Complexitylib, Models/TuringMachine/
OutputSemantics/Internal.lean, Apache 2.0 (2026). -/
namespace KnotRoundTrip.Next.Motion
open Complexity
open BarrierRoundTrip.Stars (W)
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)
variable {x y : W} {t i j n m : ℕ}

abbrev C := Cfg k M.Q
def state (x : W) (t : ℕ) := M.runCfg (M.initCfg x) t
def head (x : W) (t : ℕ) := (state M x t).input.head
def read (x : W) (t : ℕ) := (state M x t).input.read
def synced (u v : C M) := u.state=v.state ∧ u.input.head=v.input.head ∧
    u.work=v.work ∧ u.output=v.output
def history (x y : W) (t : ℕ) :=
  ∀ j≤t, synced M (state M x j) (state M y j) ∧ (j<t → read M x j=read M y j)
def compatible (S : Set W) (x : W) (t : ℕ) :=
  {y | y∈S ∧ x.length=y.length ∧ history M x y t}

theorem next {a b : C M} (s : synced M a b) (r : a.input.read=b.input.read) :
    synced M ((M.step a).getD a) ((M.step b).getD b) := by
  obtain ⟨q,h,w,o⟩ := s
  by_cases p : a.state=M.qhalt
  · have y : b.state=M.qhalt := q.symm.trans p
    simp [TM.step,p,y,synced,h,w,o]
  have y : b.state≠M.qhalt := fun v => p (q.trans v)
  have z : (fun i => (a.work i).read)=(fun i => (b.work i).read) := by rw [w]
  have c : a.output.read=b.output.read := by rw [o]
  simp only [TM.step,p,y,ite_false,Option.getD_some]
  rw [q,r,z,c,w,o]
  refine ⟨rfl,?_,rfl,rfl⟩
  cases (M.δ b.state b.input.read (fun i => (b.work i).read) b.output.read).2.2.2.1 <;>
    simp [Tape.move,h]

theorem walks (x : W) (t : ℕ) : head M x (t+1)≤head M x t+1 := by
  change ((M.step (state M x t)).getD (state M x t)).input.head≤_
  rw [TM.step]
  split
  · exact Nat.le_succ _
  exact Tape.head_move_le _ _

theorem cells (x : W) (t : ℕ) :
    (state M x t).input.cells=(Tape.init (x.map Γ.ofBool)).cells := by
  obtain ⟨_,_,e⟩ := M.runCfg_reachesIn (M.initCfg x) t
  exact TM.input_cells_eq_of_reachesIn e

theorem symbol (h : head M x t=i+1) (l : i<x.length) :
    read M x t=Γ.ofBool x[i] := by
  change (state M x t).input.cells (head M x t)=_
  rw [cells,h];exact Tape.init_ofBool_cells_lt _ _ l

theorem common (e : x.take i=y.take i) (l : i≤x.length) (u : i≤y.length)
    (a : head M x t=head M y t) (p : head M x t ≤ i) : read M x t=read M y t := by
  cases q : head M x t with
  | zero =>
    change (state M x t).input.cells (head M x t)=(state M y t).input.cells (head M y t)
    rw [cells,cells,←a,q];rfl
  | succ j =>
    have b : j < i := by omega
    have v := congrArg (fun z => z[j]?) e
    simp only [List.getElem?_take,ite_eq_left b,List.getElem?_eq_getElem (b.trans_le l),
      List.getElem?_eq_getElem (b.trans_le u),Option.some_inj] at v
    rw [symbol M q (b.trans_le l),symbol M (a.symm.trans q) (b.trans_le u),v]

theorem agree (e : x.take i=y.take i) (l : i≤x.length) (u : i≤y.length)
    (b : ∀ j<t, head M x j ≤ i) : history M x y t := by
  have a (j) (r : j≤t) : synced M (state M x j) (state M y j) := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl,rfl⟩
    | succ j ih =>
      have h := ih (by omega)
      exact next M h (common M e l u h.2.1 (b j r))
  intro j r
  exact ⟨a j r,fun w => common M e l u (a j r).2.1 (b j w)⟩
end
end KnotRoundTrip.Next.Motion
