import WholeRange

/-! Integrate both physical signs, all formula clauses and the
proposed two-bit address into a single 3-CNF *before* compression.
The ordinary public reader gets only the compressed word. It can
recover the address because it is logically pinned in all solutions.
It can recover whether the alternative exists, not an independent
copy of the old control symbol. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

namespace Sensor

open Elevator.Middle (clause)
variable {φ : CNF}

def bind (v : W) : CNF :=
  let bit := Assignment.get v
  [clause 8 (bit 0) (bit 0) (bit 0),clause 9 (bit 1) (bit 1) (bit 1)]
def form (d : Bool) (φ : CNF) (v : W) : CNF :=
  Static.formula (Elevator.Screen.source d φ) 2++bind v
def raw (d : Bool) (φ : CNF) (v : W) := (form d φ v).encode
def panel (d : Bool) (φ : CNF) (v : W) := compress (raw d φ v)
def opens (z : W) := known z 6 false

theorem typed (d : Bool) (φ : CNF) (v : W) : (form d φ v).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with g|g
  · exact Static.three _ _ _ g
  rcases List.mem_cons.mp g with rfl|e
  · rfl
  rw [List.mem_singleton.mp e];rfl
theorem eval (a : TotalAssignment) (v : W) :
    CNF.evalTotal a (bind v)=true ↔ a 8=Assignment.get v 0 ∧ a 9=Assignment.get v 1 := by
  simp [bind,clause,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal]
theorem pins (h : CNF.evalTotal a (form d φ v)=true) :
    a 8=Assignment.get v 0 ∧ a 9=Assignment.get v 1 := by
  rw [form,Pinned.eval_append,Bool.and_eq_true,eval] at h
  exact h.2

theorem suffices_old (h : CNF.evalTotal a (Pinned.gated (Elevator.Screen.source d φ))=true)
    (p : a 8=Assignment.get v 0) (q : a 9=Assignment.get v 1) :
    ∃ y, CNF.evalTotal y (form d φ v)=true ∧ y 6=a 6 := by
  let f := Elevator.Screen.source d φ
  have l := Static.counter_room f
  have r : 2≤f.encode.length := Elevator.Screen.room _ _
  obtain ⟨b,j,e⟩ := CNF.exists_evalTotal_to3Aux_internal _ _ a (Pinned.fresh f) h
  have k : 9<Pinned.counter f := by omega
  refine ⟨b,?_,j _ (by omega)⟩
  rw [form,Pinned.eval_append,Bool.and_eq_true,Static.eval,eval]
  exact ⟨e,(j _ (by omega)).trans p,(j _ k).trans q⟩

theorem straight (d : Bool) (φ : CNF) (v : W) :
    ∃ a, CNF.evalTotal a (form d φ v)=true ∧ a 6=true := by
  let a : TotalAssignment := fun i => if i<8 then decide (i≠4) else Assignment.get v (i-8)
  have t : CNF.evalTotal a (Pinned.gated (Elevator.Screen.source d φ))=true :=
    (Pinned.semantics _ _).mpr ⟨rfl,rfl,rfl,.inl rfl⟩
  exact suffices_old t (v:=v) rfl rfl

theorem alternate (d : Bool) (φ : CNF) (v : W) (l : v.length=2) :
    (∃ a, CNF.evalTotal a (form d φ v)=true ∧ a 6=false) ↔ d=true ∧ φ.Satisfiable := by
  constructor
  · rintro ⟨a,h,w⟩
    rw [form,Pinned.eval_append,Bool.and_eq_true,Static.eval] at h
    have s := CNF.evalTotal_to3Aux_sound_internal _ _ _ h.1
    have k := ((Pinned.semantics _ _).mp s).2.2.2.resolve_left (by rw [w];decide)
    have u := (Elevator.Screen.eval _ _ _).mp k
    exact ⟨u.1.2.2.2,(CNF.satisfiable_iff_functionSatisfiable_internal _).mpr ⟨_,u.2⟩⟩
  intro t
  obtain ⟨a,h,p⟩ := (Elevator.Screen.possible d φ l).mpr t
  let b : TotalAssignment := fun i => if i<8 then decide (i=0 ∨ i=2) else a (i-8)
  have k : Pinned.rest b=a := by funext i;simp [Pinned.rest,b]
  have q := (Pinned.semantics b (Elevator.Screen.source d φ)).mpr
    ⟨rfl,rfl,rfl,.inr (by rw [k];exact p)⟩
  exact suffices_old q (v:=v) (h 0 (by omega)) (h 1 (by omega))

theorem answer (d : Bool) (φ : CNF) (v : W) (l : v.length=2) :
    let z := panel d φ v
    asks z ∧
    (opens z ↔ d=true ∧ φ.Satisfiable) ∧
    (opens z ↔ Elevator.Circuit.twoSides (Elevator.Screen.board d φ) v) ∧
    (¬opens z ↔ Elevator.Circuit.completeAt (Elevator.Screen.board d φ) v) ∧
    (∀ b, known z 8 b ↔ b=Assignment.get v 0) ∧
    (∀ b, known z 9 b ↔ b=Assignment.get v 1) := by
  have t (i b) : known (panel d φ v) i b ↔
      ∃ a, CNF.evalTotal a (form d φ v)=true ∧ a i=b :=
    (recovers _ _ _).trans (semantic (typed _ _ _) _ _)
  have e : opens (panel d φ v) ↔ d=true ∧ φ.Satisfiable := (t _ _).trans (alternate _ _ _ l)
  have r := Elevator.Screen.table d φ l
  obtain ⟨a,p,k⟩ := straight d φ v
  refine ⟨((t _ _).mpr ⟨_,p,k⟩).1,e,e.trans r.2.1.symm,
    (not_congr e).trans r.2.2.1.symm,fun b => ?_,fun b => ?_⟩
  · rw [t];exact ⟨fun ⟨_,u,r⟩ => r.symm.trans (pins u).1,
      fun r => ⟨_,p,(pins p).1.trans r.symm⟩⟩
  rw [t];exact ⟨fun ⟨_,u,r⟩ => r.symm.trans (pins u).2,
    fun r => ⟨_,p,(pins p).2.trans r.symm⟩⟩
end Sensor
end
end KnotRoundTrip.Next.Overall
