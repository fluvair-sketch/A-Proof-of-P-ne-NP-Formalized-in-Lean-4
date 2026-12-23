import OwnFinishBound
import OwnVisitFive

/-! Exact countdown to the high verdict cell, followed by the two
reads, rewind and write. Both endpoints and the middle frame refer
to the original native verdict writer. -/
namespace CoastlineQ.Own.Finish
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
noncomputable section

private def count (j n : ℕ) : Fin (3*j+3) := ⟨n%(3*j+3),Nat.mod_lt _ (by omega)⟩

private theorem seekStep (j n : ℕ) (i w o : Tape) (small : n+1<3*j+3)
    (hi : i.read≠Γ.start) (hw : w.StartInvariant) (ho : o.read≠Γ.start) :
    (writePackedVerdictTM j).step (verdictCfg j 1 (count j (n+1)) Γ.blank false i w o) =
      some (verdictCfg j 1 (count j n) Γ.blank false i (w.move .right) o) := by
  have a : i.move (idleDir i.read)=i := transitionInput_eq_self hi
  have b := writeAndMove_readBack_of_startInvariant w hw .right
  have c := transitionTape_eq_self ho
  unfold transitionTape at c
  simp only [Γw.toΓ] at b c
  simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,a,b,c,count,Nat.mod_eq_of_lt small]
  rfl

private theorem seek (j : ℕ) (i o : Tape) (hi : i.read ≠ Γ.start) (ho : o.read ≠ Γ.start)
    (n : ℕ) (w : Tape) (small : n<3*j+3) (hw : w.StartInvariant) :
    (writePackedVerdictTM j).reachesIn n (verdictCfg j 1 (count j n) Γ.blank false i w o)
      (verdictCfg j 1 0 Γ.blank false i {w with head:=w.head+n} o) := by
  induction n generalizing w with
  | zero =>
    have z : count j 0=0 := Fin.ext (Nat.zero_mod _)
    rw [z]
    exact .zero
  | succ n ih =>
    have path := ih (w.move .right) (by omega) (hw.move .right)
    have same : { w.move .right with head := (w.move .right).head+n } =
        { w with head := w.head+(n+1) } := by
      exact Tape.ext (by simp only [Tape.move];omega) (Tape.move_cells w .right)
    rw [same] at path
    exact .step (seekStep j n i w o small hi hw ho) path

def reading (j : ℕ) (i w o : Tape) :=
  verdictCfg j 1 0 Γ.blank false i {w with head:=verdictAddr j} o

theorem toRead (j : ℕ) (i w o : Tape) (hi : i.read≠Γ.start) (hw : w.StartInvariant)
    (one : w.head=1) (ho : o.read≠Γ.start) :
    (writePackedVerdictTM j).reachesIn (3*j+1) (verdictCfg j 0 0 Γ.blank false i w o)
      (reading j i w o) := by
  have a : i.move (idleDir i.read)=i := transitionInput_eq_self hi
  have b := writeAndMove_readBack_of_startInvariant w hw .right
  have c := transitionTape_eq_self ho
  unfold transitionTape at c
  simp only [Γw.toΓ] at b c
  have no : w.read≠Γ.start := hw.read_ne_start one.ge
  have start : (writePackedVerdictTM j).step (verdictCfg j 0 0 Γ.blank false i w o) =
      some (verdictCfg j 1 (count j (3*j)) Γ.blank false i (w.move .right) o) := by
    simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,a,b,c,no]
    rfl
  have path := seek j i o hi ho (3*j) (w.move .right) (by omega) (hw.move .right)
  have same : { w.move .right with head := (w.move .right).head+3*j } =
      { w with head := verdictAddr j } := by
    exact Tape.ext (by simp only [Tape.move,one,verdictAddr];omega) (Tape.move_cells w .right)
  rw [same] at path
  exact .step start path

theorem fromRead (j : ℕ) (i w o : Tape) (hi : i.read≠Γ.start) (hw : w.StartInvariant)
    (ho : o.StartInvariant) (safe : o.read≠Γ.start) :
    ∃ f, (writePackedVerdictTM j).reachesIn (o.head+4) (reading j i w o) f ∧
      (writePackedVerdictTM j).halted f ∧ f.input=i ∧ (f.work 0).head=3*j+3 ∧ f.output.head=1 := by
  let v := { w with head := verdictAddr j }
  let u := v.move .right
  have hv : v.StartInvariant := hw
  have hu : u.read≠Γ.start := (hv.move .right).read_ne_start (by simp [Tape.move])
  have ai : i.move (idleDir i.read)=i := transitionInput_eq_self hi
  have shift := writeAndMove_readBack_of_startInvariant v hv .right
  have stay := transitionTape_eq_self hu
  have out := transitionTape_eq_self safe
  unfold transitionTape at stay out
  simp only [Γw.toΓ] at shift stay out
  have first : (writePackedVerdictTM j).step (reading j i w o) =
      some (verdictCfg j 2 0 v.read false i u o) := by
    unfold reading
    change (writePackedVerdictTM j).step (verdictCfg j 1 0 Γ.blank false i v o)=_
    simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,ai,shift,out]
    rfl
  have second : (writePackedVerdictTM j).step (verdictCfg j 2 0 v.read false i u o) =
      some (verdictCfg j 3 0 Γ.blank (Visit.bit v) i u o) := by
    simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,ai,stay,out]
    rfl
  obtain ⟨endAt,_⟩ := packedVerdict_commit j (Visit.bit v) i u hi hu o.head o rfl ho
  refine ⟨_,.step first (.step second endAt),rfl,rfl,?_,?_⟩
  · change u.head=3*j+3
    simp only [u,v,Tape.move,verdictAddr]
  · change ({o with head:=1}.write (Γ.ofBool (Visit.bit v))).head=1
    rw [Tape.write_head]

end
end CoastlineQ.Own.Finish
#print axioms CoastlineQ.Own.Finish.toRead
#print axioms CoastlineQ.Own.Finish.fromRead
