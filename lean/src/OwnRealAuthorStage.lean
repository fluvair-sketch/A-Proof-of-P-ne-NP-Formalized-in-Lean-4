import OwnRealAuthorSlot

/-! Exact physical replay control just before writing the high
verdict bit. The flags are recovered from the old head positions and
their moves; the state contains no unspecified simulator registers. -/
namespace CoastlineQ.Own.RealAuthor
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open Macro (Physical atStep)
open ScatterForward (Boundary carry)
noncomputable section

variable {j M : ℕ} (N : NTM (j+1)) (c : Cfg (j+1) N.Q)

def action := N.δ false c.state c.input.read (fun j => (c.work j).read) c.output.read
def writes : Actions (j+1) := fun i => ((action N c).2.1 i,(action N c).2.2.2.2.1 i)
def saved := ((action N c).2.2.1,(action N c).2.2.2.2.2)

def expected : SimQ (j+1) N.Q :=
  SimQ.scatter1 ((action N c).1,writes N c,saved N c,(action N c).2.2.2.1,
    c.input.read,c.output.read,Author.highSlot j,flags c (writes N c) .right,
    flags c (writes N c) .left,true,false)

theorem active : expected N c ≠ (NTM.singleTapeSim N).qhalt := by
  change expected N c ≠ SimQ.halt
  simp [expected,SimQ.scatter1,SimQ.halt]

theorem source (halt : (action N c).1=N.qhalt)
    (one : (writes N c (Fin.last j)).1=Γw.one) : Author.source N (expected N c) := by
  exact ⟨writes N c,saved N c,(action N c).2.2.2.1,c.input.read,c.output.read,
    flags c (writes N c) .right,flags c (writes N c) .left,false,by unfold expected;rw [halt],one⟩

theorem writes_one (one : (writes N c (Fin.last j)).1=Γw.one) (i o : Γ) :
    ((NTM.singleTapeSim N).toTM.δ (expected N c) i (fun _ => Γ.zero) o).2.1 0 = Γw.one := by
  have last : (writes N c (⟨j,Nat.lt_succ_self j⟩ : Fin (j+1))).1=Γw.one := one
  simp [NTM.toTM,NTM.singleTapeSim,expected,simDelta,scatter1Step,Author.highSlot,last,encSymW]

theorem seek {z : Physical N} (hc : Corr N M z c) (live : c.state≠N.qhalt) (n : 1≤M)
    (head : (c.work (Fin.last j)).head=1) (old : (c.work (Fin.last j)).cells 1≠Γ.one)
    (free : c.input.read≠Γ.start) (origin : c.output.StartInvariant) :
    ∃ y, (NTM.singleTapeSim N).toTM.reachesIn (cut (j+1) M+(3*j+1)) z y ∧
      y.state=expected N c ∧ y.input=c.input ∧ y.output=transitionTape c.output ∧
      (y.work 0).head=verdictAddr j ∧ (y.work 0).read=Γ.zero := by
  let Y := atStep N z (cut (j+1) M)
  obtain ⟨enter,inv⟩ := run_to_scatter1 N hc live false
  have input : Y.input=c.input := by
    unfold Y atStep cut
    rw [enter]
    exact transitionInput_eq_self free
  have output : Y.output=transitionTape c.output := by
    unfold Y atStep cut
    rw [enter]
    rfl
  have work : SimInvAt (j+1) (Y.work 0) c.work M := by
    unfold Y atStep cut
    rw [enter]
    exact inv
  have rc : (fun i => decide ((c.work i).read=Γ.start))=carry (N:=N) c (writes N c) 1 := by
    funext i
    rw [carry,decide_eq_decide,Tape.read]
    constructor
    · intro e
      have p : (c.work i).head=0 := by
        by_contra ne
        exact work.noStart i _ (by omega) e
      exact ⟨p,(N.δ_right_of_start false c.state c.input.read (fun r => (c.work r).read)
        c.output.read).2.1 i e⟩
    rintro ⟨zero,_⟩
    rw [zero]
    exact work.wfStart i
  have init : Y.state=SimQ.scatter1 ((action N c).1,writes N c,saved N c,
      (action N c).2.2.2.1,c.input.read,c.output.read,(0,0),
      carry (N:=N) c (writes N c) 1,fun _ => false,false,false) := by
    unfold Y atStep cut
    rw [enter,←rc]
    rfl
  have initial : Boundary N c M 1 (writes N c) Y := by
    refine ⟨⟨_,_,_,_,_,_,init⟩,?_,scatter1MidInv_init _ work,?_,?_⟩
    · unfold Y atStep cut
      rw [enter,blockStart_one]
    · rw [input];exact free
    · rw [output]
      exact (origin.writeAndMove _ _).read_ne_start (one_le_head_transitionTape c.output origin.1)
  obtain ⟨state,inp,out,position,zero⟩ := slot initial n init head old
  let y := atStep N Y (3*j+1)
  have atY : y.state=expected N c := state
  have real : (NTM.singleTapeSim N).toTM.reachesIn (cut (j+1) M+(3*j+1)) z y := by
    have eq : atStep N z (cut (j+1) M+(3*j+1))=y := ScatterForward.plus _ _ _ _
    rw [←eq]
    apply MacroPath.exact_trace
    exact fun e => active N c (((congrArg Cfg.state eq).trans atY).symm.trans e)
  exact ⟨y,real,atY,inp.trans input,out.trans output,position,zero⟩

end
end CoastlineQ.Own.RealAuthor
#print axioms CoastlineQ.Own.RealAuthor.seek
#print axioms CoastlineQ.Own.RealAuthor.writes_one
