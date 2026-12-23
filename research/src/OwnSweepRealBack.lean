import OwnSweepRealData

/-! Follow the real rewind from the GATHER sentinel to any head h.
The end configuration from the full macro proof identifies all seven
stored registers, as well as the entire unchanged writable tape. -/
namespace CoastlineQ.Own.SweepReal
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro (Physical atStep)
open RealAuthor (cut)
noncomputable section

variable {k M : ℕ} {N : NTM k} {z : Physical N} {c : Cfg k N.Q}

private theorem origin (scan : Gather.Scan N c.work M (3*k*M) z) :
    ((atStep N z 1).work 0).cells 0=Γ.start := by
  obtain ⟨q,acc,a,b,p,rf,high,st,_⟩ := scan.state
  have blank : (z.work 0).read=Γ.blank := by
    rw [Tape.read,scan.head,←Gather.end_cell]
    exact scan.inv.sentinel _ le_rfl
  have e := gather_sentinel N false q acc a b p rf high z st blank
  unfold atStep
  rw [e]
  change ((z.work 0).writeAndMove Γw.blank.toΓ .left).cells 0=Γ.start
  have idle := writeAndMove_readBack (z.work 0) (by rw [blank]; decide) Dir3.left
  rw [blank] at idle
  change (z.work 0).writeAndMove Γw.blank.toΓ .left = (z.work 0).move .left at idle
  rw [idle,Tape.move_cells]
  exact scan.inv.cell0

def offset (k M h : ℕ) := 1+3*k*M+1+(3*k*M-h)

theorem rewind {j : ℕ} (N : NTM (j+1)) {z : Physical N} {c : Cfg (j+1) N.Q}
    (corr : Corr N M z c) (live : c.state≠N.qhalt) (h : ℕ) (bound : h≤3*(j+1)*M) :
    ∃ y, (NTM.singleTapeSim N).toTM.reachesIn (offset (j+1) M h) z y ∧
      y.state=stored N c ∧ y.input=transitionInput c.input ∧ y.output=transitionTape c.output ∧
      (y.work 0).head=h ∧ (y.work 0).cells=(z.work 0).cells := by
  let p := 3*(j+1)*M
  let g := atStep N z (1+p)
  let r := atStep N g 1
  have gather : Gather.Scan N c.work M p g :=
    Gather.sweep (Nat.succ_pos _) corr live le_rfl
  have back : Gather.Returning N p r := Gather.sentinel gather
  have first : (r.work 0).cells 0=Γ.start := origin (c:=c) gather
  obtain ⟨⟨q,f,o,d,a,b,flags⟩,st⟩ := back.state
  have endAt := rewind_sweep N false q f o d a b flags r p st back.head first back.clear
    back.input back.output
  have through : atStep N z (cut (j+1) M)=atStep N r (p+1) := by
    rw [cut,Gather.end_cell]
    change atStep N z (1+p+1+(1+p))=_
    rw [Gather.plus N z (1+p+1),Gather.plus N z (1+p) 1]
    change atStep N r (1+p) = atStep N r (p+1)
    exact congrArg (atStep N r) (Nat.add_comm 1 p)
  have both := endAt.symm.trans (through.symm.trans (run_to_scatter1 N corr live false).1)
  have same : SimQ.rewind (q,f,o,d,a,b,flags)=stored N c :=
    congrArg (fun z : Physical N => undo z.state) both
  have inp : r.input=transitionInput c.input := congrArg Cfg.input both
  have out : r.output=transitionTape c.output := congrArg Cfg.output both
  have cellEq := congrArg (fun z : Physical N => (z.work 0).cells) both
  have cells : (r.work 0).cells=(z.work 0).cells := cellEq
  let y := atStep N r (p-h)
  have segment := rewind_sweep_states N false q f o d a b flags r p st back.head back.clear
    back.input back.output (p-h) (Nat.sub_le ..)
  have stY : y.state = SimQ.rewind (q,f,o,d,a,b,flags) := congrArg Cfg.state segment
  have time : atStep N z (offset (j+1) M h)=y := by
    unfold offset
    rw [Gather.plus N z (1+3*(j+1)*M+1),Gather.plus N z (1+3*(j+1)*M) 1]
  have active : y.state ≠ (NTM.singleTapeSim N).toTM.qhalt := by
    rw [stY]
    exact fun eq => Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj eq))
  refine ⟨y,?_,stY.trans same,(congrArg Cfg.input segment).trans inp,
    (congrArg Cfg.output segment).trans out,?_,?_⟩
  · rw [←time]
    apply MacroPath.exact_trace
    exact fun e => active ((congrArg Cfg.state time.symm).trans e)
  · have eq : (y.work 0).head=p-(p-h) := congrArg (fun z : Physical N => (z.work 0).head) segment
    rw [eq,Nat.sub_sub_self (show h≤p from bound)]
  · exact (congrArg (fun z : Physical N => (z.work 0).cells) segment).trans cells

end
end CoastlineQ.Own.SweepReal
#print axioms CoastlineQ.Own.SweepReal.rewind
