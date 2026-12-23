import FoldTrial
import ContactResult

/-! A true information cut of unbounded depth. The same marker
controls (i) activation, (ii) a globally reliable test that proposes
an improved certificate and (iii) the genuine winding fiber. Both
sides are images under the whole-source compression, not boards
with an extra task channel. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

namespace Row
variable {m : ℕ}

def unitC : Clause := Elevator.Middle.clause 0 true true true
def endC (d : Bool) : Clause := Elevator.Middle.clause 0 false false d
def initial (m : ℕ) : CNF := List.replicate (m+1) unitC
def formula (m : ℕ) (d : Bool) : CNF := initial m++[endC d]
def data (m : ℕ) (d : Bool) := (formula m d).encode
def raw (m : ℕ) (d : Bool) := Overall.source (data m d)
def panel (m : ℕ) (d : Bool) := compress (raw m d)
def position (m : ℕ) := 14*m+22
def cut (m : ℕ) := place (position m)
theorem shape (m : ℕ) (d : Bool) : (formula m d).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with l|r
  · have := (List.mem_replicate.mp l).2
    rw [this];rfl
  rw [List.mem_singleton.mp r];rfl
theorem initial_length (m : ℕ) : (initial m).encode.length=14*(m+1) := by
  have l (n : ℕ) : (CNF.encode (List.replicate n unitC)).length=14*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,CNF.encode_cons,List.length_append,List.length_append,
        show unitC.encode.length=12 from rfl,show [true,false].length=2 from rfl,ih];omega
  exact l _
theorem count (m : ℕ) (d : Bool) : (data m d).length=14*m+28 := by
  rw [data,formula,CNF.encode_append,List.length_append,initial_length,
    show (CNF.encode [endC d]).length=14 from by cases d <;> rfl]
  omega
def block (m : ℕ) := (initial m).encode++[false,false,false,true,false,false,false,true]
theorem block_size (m) : (block m).length=position m := by
  simp [block,initial_length,position];omega
theorem last (m : ℕ) (d : Bool) :
    data m d=block m++[d,d,false,true,true,false] := by
  rw [data,formula,CNF.encode_append,block,List.append_assoc];rfl
theorem layer (m : ℕ) (d : Bool) : panel m d= Overall.fixed (data m d) := hit _
theorem question (m : ℕ) (d : Bool) : Elevator.Middle.asks (panel m d) := (verdict _).mpr (yes _)
theorem stable (m : ℕ) (d : Bool) : clean (panel m d) := (viable _).mpr (yes _)
theorem truth (m : ℕ) (d : Bool) : (data m d∈SAT.language ↔ d=true) := by
  have f (a : TotalAssignment) : CNF.evalTotal a (formula m d)=true ↔ a 0=true ∧ d=true := by
    have u : CNF.evalTotal a (initial m)=true ↔ a 0=true := by
      simp [initial,unitC,Elevator.Middle.clause,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal]
    rw [formula,Pinned.eval_append,Bool.and_eq_true,u]
    cases g : a 0 <;> cases d <;> simp [endC,Elevator.Middle.clause,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,g]
  rw [data,ThreeSAT.mem_language_iff_reduction_mem,
    Twin.direct (φ:=formula m d) rfl (shape _ _),ThreeSAT.encode_mem_language_iff,
    and_iff_right (shape m d),CNF.satisfiable_iff_functionSatisfiable_internal]
  exact ⟨fun ⟨a,p⟩ => ((f a).mp p).2,fun h => ⟨fun _ => true,(f _).mpr ⟨rfl,h⟩⟩⟩

theorem trigger_iff (m : ℕ) (d : Bool) : trigger (panel m d) ↔ d=true :=
  (layer m d).symm ▸ (special (data m d)).trans (truth m d)
theorem length (m : ℕ) (d : Bool) : (panel m d).length=42*m+96 := by
  rw [panel,word_size,raw,exact_size,count];omega

theorem cell (m : ℕ) (d : Bool) :
    (panel m d).take (cut m)=preamble++doubleBits (block m) ∧
    (panel m d)[cut m]?=some d := by
  have l : position m < (data m d).length := by rw [count,position];omega
  rw [layer,Overall.fixed,cut]
  have t := take_col (data m d) ((data m d).map Bool.not) l
  have f : (data m d).take (position m)=block m := by rw [last,←block_size,List.take_left]
  have g : Assignment.get (data m d) (position m)=d := by
    rw [last,←block_size,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rwa [f,g] at t
theorem cut_at (m : ℕ) : Cache.Cut (panel m false) (panel m true) (cut m) :=
  ⟨(length _ _).trans (length _ _).symm,(cell _ _).1.trans (cell _ _).1.symm,
    by rw [length,cut,place,position];omega,
    by rw [(cell _ _).2,(cell _ _).2];decide⟩
end Row
end
end KnotRoundTrip.Next.Overall.Fold
