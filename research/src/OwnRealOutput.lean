import OwnOutControl
import OwnRealAuthor
import OwnCylinder

/-! The whole packet is already present at time zero of the actual
checkpoint. Only its terminal transition may overwrite output cells.
This fact does not require a language decision or qualification. -/
namespace CoastlineQ.Own.RealOutput
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open scoped Classical
noncomputable section

variable {M : TM 1} {F : OutControl.Colors M} {c z : Cfg 1 M.Q} {t : ℕ}

private theorem same (o : Tape) (w : Γw) (d : Dir3)
    (mark : o.StartInvariant) (back : w.toΓ = o.read ∨ o.read=Γ.start) :
    (o.writeAndMove w.toΓ d).cells = o.cells ∧
    (d=Dir3.stay → (o.writeAndMove w.toΓ d).read = o.read) := by
  have stable : o.write w.toΓ = o := by
    by_cases first : o.head=0
    · rw [Tape.write,ite_eq_left first]
    have e := back.resolve_right (mark.read_ne_start (by omega))
    rw [Tape.write,ite_eq_right first,e,Tape.read,Function.update_eq_self]
  rw [Tape.writeAndMove,stable]
  exact ⟨Tape.move_cells _ _,fun e => by rw [e];rfl⟩

theorem advance (law : OutControl.Law M F) (p : M.step c=some z)
    (well : c.output.StartInvariant) (ok : F.ok c.state) (seen : F.seen c.state c.output.read)
    (go : z.state≠M.qhalt) :
    F.ok z.state ∧ F.seen z.state z.output.read ∧ z.output.cells=c.output.cells := by
  have live := M.state_ne_qhalt_of_step p
  rw [TM.step,ite_eq_right live] at p
  obtain rfl := (Option.some.inj p).symm
  have rule := law c.state c.input.read (c.work 0).read c.output.read live ok seen
  have one : (fun _ : Fin 1 => (c.work 0).read)=(fun i => (c.work i).read) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [one] at rule
  obtain ⟨fresh,back,carry⟩ := rule go
  let a := M.δ c.state c.input.read (fun i => (c.work i).read) c.output.read
  have u := same c.output a.2.2.1 a.2.2.2.2.2 well back
  exact ⟨fresh,carry _ u.2,u.1⟩

theorem preserve (law : OutControl.Law M F) (p : M.reachesIn t c z)
    (well : c.output.StartInvariant) (ok : F.ok c.state) (seen : F.seen c.state c.output.read)
    (live : z.state≠M.qhalt) : z.output.cells=c.output.cells := by
  induction p with
  | zero => rfl
  | @step c y n z step rest ih =>
    have go : y.state≠M.qhalt := by
      cases rest with
      | zero => exact live
      | step h _ => exact M.state_ne_qhalt_of_step h
    obtain ⟨valid,read,eq⟩ := advance law step well ok seen go
    have w : y.output.StartInvariant := by
      unfold Tape.StartInvariant
      rw [eq]
      exact well
    exact (ih w valid read live).trans eq

theorem first (desc u v : Bits) :
    (Tape.init ((pair desc u).map Γ.ofBool)).cells 1=
      Γ.ofBool ((pair desc v)[0]?.getD false) := by
  cases desc <;> rfl

variable {j : ℕ} (A : TM j) {z : Cfg 1 (machine A).toTM.Q}

/-- Arbitrary physical suffix. Its true binary length field is
retained in the output equality, even when it is not the suffix. -/
theorem raw (pad : Bits)
    (path : (machine A).toTM.reachesIn t (rawCompilerCheckpoint A pad) z)
    (live : z.state≠(machine A).toTM.qhalt) :
    z.output.cells=(Tape.init ((pair (Cylinder.desc A)
      (Cylinder.desc A ++ pad).length.bits).map Γ.ofBool)).cells := by
  let c := rawCompilerCheckpoint A pad
  have start : (OutControl.colors A).ok c.state ∧
      ∀ o, (OutControl.colors A).seen c.state o := by
    have state : c.state=(rawCompilerCheckpoint A (Shore.suffix 0)).state :=
      (rawCompiler_checkpoint_state A pad).trans (rawCompiler_checkpoint_state A (Shore.suffix 0)).symm
    rw [state]
    exact OutControl.init A 0
  have marks : c.output.StartInvariant :=
    (reachesIn_startInvariant (rawCompiler_checkpoint_run A pad) (Tape.StartInvariant.init_ofBool _)
      (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil).2.2
  exact preserve (OutControl.law A) path marks start.1 (start.2 _) live

/-- The first bit belongs to the self-delimiting descriptor, hence
is independent of which length-field string the caller supplies. -/
theorem cell (pad : Bits)
    (path : (machine A).toTM.reachesIn t (rawCompilerCheckpoint A pad) z)
    (live : z.state≠(machine A).toTM.qhalt) :
    z.output.cells 1=Γ.ofBool ((pair (Cylinder.desc A) pad)[0]?.getD false) := by
  rw [raw A pad path live]
  exact first _ _ _

theorem page (pad : ℕ)
    (path : (machine A).toTM.reachesIn t (Finish.checkpoint A pad) z)
    (live : z.state≠(machine A).toTM.qhalt) :
    z.output.cells 1=Γ.ofBool ((Shore.page A pad)[0]?.getD false) := by
  rw [raw A (Shore.suffix pad) path live]
  exact first (Cylinder.desc A) _ (Shore.total A pad)

theorem author (pad : ℕ)
    (path : (machine A).toTM.reachesIn t (Finish.checkpoint A pad) z)
    (event : RealAuthor.Event A z) :
    z.output.read=Γ.ofBool ((Shore.page A pad)[0]?.getD false) := by
  obtain ⟨_,_,_,head,_,_,_,step,_⟩ := event
  rw [Tape.read,head]
  exact page A pad path (TM.state_ne_qhalt_of_step step)

end
end CoastlineQ.Own.RealOutput
#print axioms CoastlineQ.Own.RealOutput.preserve
#print axioms CoastlineQ.Own.RealOutput.raw
#print axioms CoastlineQ.Own.RealOutput.cell
#print axioms CoastlineQ.Own.RealOutput.page
#print axioms CoastlineQ.Own.RealOutput.author
