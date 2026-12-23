import ThirdUse
import BatteryAnchor

/-! The full-read argument is independent of the number of hidden
states. It also covers rivals of different lengths. After the input
blank, ambiguity in any time-varying target is exactly ambiguity
inside one fibre of the public encoding. -/
namespace Elevator.Third.Fiber
open Complexity
open scoped Classical
noncomputable section
variable {n t : ℕ} {x y : Bits}

theorem blank (x : Bits) : tape x (x.length+1)=Γ.blank := by
  rw [tape,Tape.init_cells_succ,List.getElem?_map,List.getElem?_eq_none le_rfl];rfl

theorem until_blank (e : agrees x y (x.length+2)) : x=y := by
  have len : y.length=x.length := by
    rcases lt_trichotomy y.length x.length with a|a|a
    · exact absurd ((e (y.length+1) (by omega)).trans (blank y)) (Walk.nonblank x a)
    · exact a
    · exact absurd ((e (x.length+1) (by omega)).symm.trans (blank x)) (Walk.nonblank y a)
  exact Depth.word_eq len fun i l => e i (by omega)

variable (M : TM n)

theorem acquired (time : x.length+1≤t) :
    joint (Cache.machine M) x y t ↔ x=y := by
  constructor
  · intro h
    have hit : arrival (Cache.machine M) x (x.length+1) (x.length+1) :=
      ⟨(Cache.position M x le_rfl).1,fun i l => ((Cache.position M x l.le).1).trans_lt l⟩
    have p := (just_after _ _ _ _).mp (move _ _ _ time h)
    rw [(old_cross _ _ hit).2] at p
    exact until_blank p
  · rintro rfl
    exact ⟨fun _ _ => rfl,rfl⟩

def returned (x : Bits) :=
  localPart (run (Cache.machine M) x (2*x.length+4))

theorem stored : returned M x=returned M y ↔ x=y := by
  constructor
  · intro eq
    refine until_blank fun i _ => ?_
    have e := congrArg (fun c : Local (n+1) (Cache.machine M).Q =>
      (c.2.2.1 (Fin.last n)).cells i) eq
    exact (Cache.retained M x i).symm.trans (e.trans (Cache.retained M y i))
  · rintro rfl;rfl

variable {Z : Type} (raw : Z → Bits)

def trace (z : Z) (t : ℕ) := fun i : Fin (t+1) => read (Cache.machine M) (raw z) i.val

theorem comparable (z w : Z) (t : ℕ) :
    trace M raw z t=trace M raw w t ↔ joint (Cache.machine M) (raw z) (raw w) t := by
  rw [intersection]
  exact ⟨fun e i lt => congrFun e ⟨i,lt⟩,fun e => funext fun i => e _ i.isLt⟩

theorem remembers : Decision.Recall (trace M raw) :=
  fun {_ _ _ _} le e => (comparable _ _ _ _ _).mpr
    (move _ _ _ le ((comparable _ _ _ _ _).mp e))

theorem last (z w : Z) (late : (raw z).length+1≤t) :
    trace M raw z t=trace M raw w t ↔ raw z=raw w :=
  (comparable M raw z w t).trans (acquired M late)

theorem dynamic (Q : Z → ℕ → Prop) (z : Z) (late : (raw z).length+1≤t) :
    Decision.contested (trace M raw) Q z t ↔
      ∃ w, raw z=raw w ∧ ¬(Q z t ↔ Q w t) :=
  exists_congr fun w => and_congr (last M raw z w late) Iff.rfl

/-- Arbitrary answer sets also cover search tasks and nonunique
witnesses. A contradiction at handoff needs failure for all admissible
outputs on one and the same public word. -/
theorem choices {A : Type} (accept : Z → ℕ → A → Prop) (z : Z)
    (late : (raw z).length+1≤t) :
    (∃ a, ∀ w, trace M raw z t=trace M raw w t → accept w t a) ↔
    ∃ a, ∀ w, raw z=raw w → accept w t a :=
  exists_congr fun _ => forall_congr' fun w => imp_congr (last M raw z w late) Iff.rfl

/-- No finiteness hypothesis on Z, the domain of possible hidden
descriptions. Decision.solved permits arbitrary mathematical readout. -/
theorem static (Q : Z → Prop) :
    ¬Decision.solved (trace M raw) (fun z _ => Q z) ↔
      ∃ z w, raw z=raw w ∧ ¬(Q z ↔ Q w) := by
  rw [Decision.diagonal (trace M raw) (fun z _ => Q z) (remembers M raw)]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨w,e,d⟩ := h ((raw z).length+1)
    exact ⟨z,w,(last M raw z w le_rfl).mp e,d⟩
  · rintro ⟨z,w,h,d⟩
    exact ⟨z,fun _ => ⟨w,by unfold trace;rw [h],d⟩⟩

theorem public_target (question : Bits → ℕ → Prop) :
    Decision.solved (trace M raw) (fun z t => question (raw z) t) := by
  rw [Decision.strategy (trace M raw) (fun z t => question (raw z) t) (remembers M raw)]
  intro z
  refine ⟨(raw z).length+1,?_⟩
  rw [dynamic M raw _ _ le_rfl]
  exact fun ⟨w,h,d⟩ => d (by rw [h])

end
end Elevator.Third.Fiber
#print axioms Elevator.Third.Fiber.acquired
#print axioms Elevator.Third.Fiber.stored
#print axioms Elevator.Third.Fiber.dynamic
#print axioms Elevator.Third.Fiber.choices
#print axioms Elevator.Third.Fiber.static
#print axioms Elevator.Third.Fiber.public_target
