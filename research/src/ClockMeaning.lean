import ClockTicks

/-! Does each clock still represent the same Boolean problem? The
original exact-one contract determines the entire filling. Comparing
two different local time coordinates without conversion complements
that contract on one side. -/
namespace BarrierRoundTrip.Preset
open Complexity
open Weave.OddCube (Corner Filling)
open Weave.Cauchy (half)
open Thread (Built)
open Stars (W)
open scoped Classical
noncomputable section

def exactOne (r : Filling) :=
  ∀ a b c, K15Code.read13b (half r (K15Code.name a b c))=true ↔
    K15Code.bit a + K15Code.bit b + K15Code.bit c = 1

theorem standard : exactOne K15Code.f := K15Code.exact

theorem rigid (r : Filling) : exactOne r ↔ r=K15Code.f := by
  constructor
  · intro law
    funext i
    rcases i with ⟨a,b,c⟩
    have e : K15Code.name a b (b ^^ c)=(a,b,c) := by
      cases b <;> cases c <;> rfl
    have eq := Bool.eq_iff_iff.mpr ((law a b (b ^^ c)).trans (standard a b (b ^^ c)).symm)
    rw [e,physical,physical] at eq
    exact eq
  · rintro rfl;exact standard

theorem valid_clock (c : Bool) : exactOne (mask c) ↔ c=false := by
  rw [rigid]
  cases c
  · exact iff_of_true tick_zero rfl
  · refine iff_of_false (fun same => ?_) (by decide)
    have e := congrFun same Weave.OddCube.origin
    contradiction

/-- For an odd window precisely one raw filling obeys the old
contract. Thus they cannot both be used as uncalibrated solutions
of that same contract. -/
theorem exclusive (w : Window) (odd : w.period%2=1) :
    (exactOne (ticks w.remaining) ↔ ¬exactOne (ticks w.elapsed)) ∧
    ¬(exactOne (ticks w.remaining) ∧ exactOne (ticks w.elapsed)) := by
  have d := w.changes.1.mpr odd
  rw [ticks,ticks,valid_clock,valid_clock]
  cases h : oddBit w.remaining <;> cases e : oddBit w.elapsed <;> simp_all

/-- Taking an increment at two successive prescribed instants
gives exactly the same bit in the two temporal coordinates. -/
theorem consecutive {x y : W} (ok : Built x y) (a : W) (i : Corner)
    (w v : Window) (sameStart : w.beginAt=v.beginAt) (sameBell : w.bell=v.bell)
    (advance : v.readAt=w.readAt+1) :
    (alarmBit y a w i ^^ alarmBit y a v i)=Thread.marked y a ∧
    (elapsedBit y a w i ^^ elapsedBit y a v i)=Thread.marked y a := by
  obtain ⟨h,u,_⟩ := Thread.unique ok
  have succ (n : ℕ) : oddBit n ≠ oddBit (n+1) := by
    rw [odd_add,show oddBit 1=true by decide]
    cases oddBit n <;> decide
  have e : v.elapsed=w.elapsed+1 := by
    have := w.lo;unfold Window.elapsed;omega
  have r : w.remaining=v.remaining+1 := by
    have := v.hi;unfold Window.remaining;omega
  have read (p q : Bool) (ne : p≠q) :
      (verdict y a p i ^^ verdict y a q i)=Thread.marked y a := by
    apply Bool.eq_iff_iff.mpr
    rw [show ∀ a b : Bool, (a ^^ b)=true ↔ a≠b by decide,
      opposite ok u,Thread.marked,decide_eq_true_iff,Thread.singleton ok u,and_iff_left ne]
  exact ⟨read _ _ (by rw [r];exact Ne.symm (succ _)),read _ _ (by rw [e];exact succ _)⟩

/-- The same positive and negative timing effect is already present on
the controlled family, at the same address 11 for every size. -/
theorem control (n : ℕ) (w : Window) (odd : w.period%2=1) (i : Corner) :
    let y := Plain.Control.board (Plain.Control.tape n)
    let h : W := [true,true]
    let easy : W := [false,false]
    (alarmBit y h w i ≠ elapsedBit y h w i) ∧
    (alarmBit y easy w i = elapsedBit y easy w i) ∧
    (Plain.spare y h ∧ Stars.live y easy) := by
  let s := Plain.Control.tape n
  let y := Plain.Control.board s
  have linked := Plain.Control.linked s
  have sp := (Plain.Control.unique s [true,true]).mpr rfl
  have u := (Plain.spare_iff linked _).mp sp
  have live : Stars.live y [false,false] := ⟨_,Plain.Control.actual _ _ _ (by decide)⟩
  have first (b : Bool) : Plain.residue y [true,true] (mask b)=mask b := by
    have r := Plain.modes linked u.1 SecondExchange.odd_k15 (mask b)
    rw [Plain.residue,ite_eq_left u.1]
    funext j;rw [r.1,r.2.2,ite_eq_right u.2];exact Bool.xor_false _
  have second (b : Bool) : Plain.residue y [false,false] (mask b)=Cut.blank := by
    have v := Thread.valid_live live
    have r := Plain.modes linked v SecondExchange.odd_k15 (mask b)
    rw [Plain.residue,ite_eq_left v]
    funext j;rw [r.1,r.2.2,ite_eq_left live];exact Bool.xor_self _
  refine ⟨?_,?_,sp,live⟩
  · change verdict y [true,true] (oddBit w.remaining) i ≠ verdict y [true,true] (oddBit w.elapsed) i
    rw [verdict,verdict,word,word,first,first,physical,physical,mask,mask]
    have ne := w.changes.1.mpr odd
    exact (by decide : ∀ c p q : Bool, p≠q → Weave.OddCube.bitXor c p ≠
      Weave.OddCube.bitXor c q) _ _ _ ne
  · change verdict y [false,false] (oddBit w.remaining) i = verdict y [false,false] (oddBit w.elapsed) i
    rw [verdict,verdict,word,word,second,second]

end
end BarrierRoundTrip.Preset
#print axioms BarrierRoundTrip.Preset.rigid
#print axioms BarrierRoundTrip.Preset.exclusive
#print axioms BarrierRoundTrip.Preset.consecutive
#print axioms BarrierRoundTrip.Preset.control
