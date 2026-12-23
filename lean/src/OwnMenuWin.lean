import OwnMenuTest
import OwnNoEmit

/-! The real negative run is proved, not assumed. At this point
the truth of the answer is available before qualifying the page. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j d n s t B : ℕ} (A : TM j) (q : (machine A).toTM.Q)

def Captures :=
  ∀ (pad t : ℕ), 0<pad → 0<t →
    ∀ f, A.reachesIn t (A.initCfg (Shore.page A pad)) f → A.halted f → f.output.cells 1=Γ.one →
    ∃ z, (machine A).toTM.reachesIn (RealAuthor.whenAt A pad t) (Finish.checkpoint A pad) z ∧
      z.state=q ∧ RealAuthor.Event A z

def excluded (d : ℕ) :=
  ∀ u z, (machine A).toTM.reachesIn u (Finish.checkpoint A d) z → ¬Author.emits A z.state

structure Result (d t s B : ℕ) : Prop where
  outcome : Contest.Outcome A d t B
  denied : ¬job U F B (Shore.page A d)
  clock : s+(10+6*(j+1)*t)=Contest.last A d t
  none : excluded A d
  all : Authorize A q d s B

theorem positive {L : Language} {T : ℕ → ℕ} (run : Pace.Exact L A T) (p : Bits) :
    0<T p.length := by
  obtain ⟨_,r,_,one,_⟩ := run p
  by_contra! early
  rw [Nat.eq_zero_of_le_zero early] at r
  have z := TM.reachesIn_zero_iff.mp r
  rw [←z] at one
  exact Nat.zero_ne_one one

theorem win {T L : ℕ → ℕ} (safe : Publish.Safe A) (origin : Captures A q)
    (run : Pace.Exact (question L) A T) (large : 0<d)
    (price : (Shore.page A d).length^3≤L (Shore.page A d).length)
    (print : Contest.Printed A d (T (Shore.page A d).length))
    (m : Mark A q d s)
    (clock : RealAuthor.whenAt A d (T (Shore.page A d).length)=s) :
    Result A q d (T (Shore.page A d).length) s (L (Shore.page A d).length) := by
  subst s
  let p := Shore.page A d
  let t := T p.length
  obtain ⟨f,r,h,one,yes,no⟩ := run p
  have pos := positive A run p
  have timing : RealAuthor.whenAt A d t+(10+6*(j+1)*t)=Contest.last A d t :=
    gap j p.length (Shore.total A d).length t pos
  have outside : p∉question L := by
    intro job
    have accept := yes job
    rcases job with old|new
    · exact Contest.impossible A d pos r h one print accept old
    obtain ⟨z,path,state,event⟩ := origin d t large pos f r h accept
    exact impossible A q m print path state event ((Nat.le_add_right ..).trans_eq timing) new
  have bad : ¬Contest.job (L p.length) p := fun h => outside (.inl h)
  have veto : ¬job U F (L p.length) p := fun h => outside (.inr h)
  have size : (Tag.select p).length=Shore.width p := by
    unfold p
    rw [print.row,Tag.length,Shore.packet_length]
  have orig := mt (Contest.includes price size) bad
  have off : f.output.cells 1≠Γ.one := by rw [no outside];decide
  obtain ⟨z,pr,done,_⟩ := Finish.exact_run A d pos r h one
  refine ⟨⟨bad,orig,print.room,⟨z,pr,done⟩,f,r,h,iff_of_false orig off⟩,
    veto,timing,?_,authorize A q m veto⟩
  exact fun _ _ path => NoEmit.main A d r h (fun _ _ pre e => safe.negative r h off pre e) path

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.win
