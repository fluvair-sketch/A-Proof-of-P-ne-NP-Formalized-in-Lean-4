import OwnSweepTest

/-! On a true label, a witness can choose its own rejection
location after it sees the packet. Acceptance would physically
reach that location, including both mandatory head reads. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j d n s B : ℕ} (A : TM j) (q u v : (machine A).toTM.Q) {T L : ℕ → ℕ}

structure Basis (A : TM j) (q u v : (machine A).toTM.Q) (T L : ℕ → ℕ) : Prop where
  run : Pace.Exact (question L) A T
  gentle : Growth.modest T
  norm : Reset.marked A
  safe : Publish.Safe A
  src : Menu.Captures A q
  signed : Author.emits A q
  plus : Covers A u true
  minus : Covers A v false
  live : u≠(machine A).toTM.qhalt
  negative : v≠(machine A).toTM.qhalt
  diff : v≠u

theorem origin (M : TM j) (r : Pace.Exact (question L) (RealAuthor.sourceMachine M) T)
    (g : Growth.modest T) :
    Basis (RealAuthor.sourceMachine M) (RealAuthor.fixed M) (SweepReal.ctrl M true)
      (SweepReal.ctrl M false) T L :=
  ⟨r,g,Publish.marked (Reset.normalize M),Publish.safe (Reset.normalize M),
    fun d _ big pos _ path halt yes => RealAuthor.fixed_author M d big pos path halt yes,
    RealAuthor.fixed_emits M,covers M true,covers M false,SweepReal.live M true,
    SweepReal.live M false,SweepReal.ne M⟩

def terminal (j s : ℕ) := s-(3*j+2)

structure Result (d t s B : ℕ) : Prop where
  signed : Menu.Result A q d t s B
  line : span j t≤terminal j s
  genuine : Track A v d (terminal j s) (span j t)
  authorized : KeptAll A u d (terminal j s) (span j t) B

theorem win (basis : Basis A q u v T L) (large : 0<d)
    (price : (Shore.page A d).length^3≤L (Shore.page A d).length)
    (print : Contest.Printed A d (T (Shore.page A d).length))
    (m : Menu.Mark A q d s)
    (clock : RealAuthor.whenAt A d (T (Shore.page A d).length)=s)
    (tag : Label A u d (terminal j s) (span j (T (Shore.page A d).length))) :
    Result A q u v d (T (Shore.page A d).length) s (L (Shore.page A d).length) := by
  subst s
  let p := Shore.page A d
  let t := T p.length
  let s := RealAuthor.whenAt A d t
  let Z := terminal j s
  obtain ⟨f,r,h,one,yes,no⟩ := basis.run p
  have pos := Menu.positive A basis.run p
  have timing : s+(10+6*(j+1)*t)=Contest.last A d t :=
    Menu.gap j p.length (Shore.total A d).length t pos
  have hi : s≤Contest.last A d t := (Nat.le_add_right ..).trans_eq timing
  have low : Z≤(Select.packet A d).d := (Nat.sub_le ..).trans (hi.trans print.room)
  have line : span j t≤Z := by
    have a : span j t+(3*j+2)≤s := short j p.length (Shore.total A d).length t pos
    unfold Z terminal
    omega
  have outside : p∉question L := by
    intro solved
    have accept := yes solved
    rcases solved with (old|new)|choose
    · exact Contest.impossible A d pos r h one print accept old
    · obtain ⟨z,path,state,event⟩ := basis.src d t large pos f r h accept
      exact Menu.impossible A q m print path state event hi new
    have route := basis.plus d t large pos f r h accept
    exact impossible A u route basis.live tag low line choose
  have first : ¬Contest.job (L p.length) p := fun h => outside (.inl (.inl h))
  have second : ¬Menu.job Menu.U Menu.F (L p.length) p := fun h => outside (.inl (.inr h))
  have third : ¬jobWith Bad (L p.length) p := fun h => outside (.inr h)
  have size : (Tag.select p).length=Shore.width p := by
    unfold p
    rw [print.row,Tag.length,Shore.packet_length]
  have orig := mt (Contest.includes price size) first
  have off : f.output.cells 1≠Γ.one := by rw [no outside];decide
  obtain ⟨z,pr,done,_⟩ := Finish.exact_run A d pos r h one
  have out : Contest.Outcome A d t (L p.length) :=
    ⟨first,orig,print.room,⟨z,pr,done⟩,f,r,h,iff_of_false orig off⟩
  have silent : Menu.excluded A d :=
    fun _ _ path => NoEmit.main A d r h (fun _ _ pre e => basis.safe.negative r h off pre e) path
  exact ⟨⟨out,second,timing,silent,Menu.authorize A q m second⟩,line,
    basis.minus d t large pos f r h (no outside),all A u third tag low line⟩

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.origin
#print axioms CoastlineQ.Own.Sweep.win
