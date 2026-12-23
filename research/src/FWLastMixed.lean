import FWLastReplay

/-! A terminal merge preserving the genuine prefix has a second failure
    outside the chosen core. Both failures are newly activated KEEP rows
    if the two source codes each have only one global failure. -/
namespace FinalWeave.LastStep
open Complexity Complexity.CircuitCode KnotRoundTrip.Next Coast.Native
open Feedback.Native (agrees demand)
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant
open CoastlineQ.Own.Cube (Fault forcedSet member compulsory)
open CoastlineQ.Own.Cube.Bundle (Trail Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (answer failure log)
open scoped Classical
noncomputable section
variable {p c x y : Bits} {F H : Bits → Bits} {t j l : ℕ} {T : Finset Bits}
    {A : TM j} {C D G : RawCircuit}

theorem held (a : Trail.Final F H p (t+1) T)
    (keep : agrees p c (log F H p t).tests) :
    Alone p T c (failure F H p t) := by
  refine ⟨(a.rows t (Nat.lt_succ_self _)).2.1.1,keep.1,fun r m => ?_⟩
  obtain ⟨k,lt,rfl⟩ := a.appears.mp m
  constructor
  · intro bad
    by_cases eq : k=t
    · rw [eq]
    exact (bad (keep.2 _ ((a.mem (Nat.le_succ t)).mpr ⟨k,by omega,rfl⟩))).elim
  intro eq
  rw [eq]
  exact (terminal a).2.2.1 _ keep

theorem two_faults (a : Trail.Final F H p (t+1) T)
    (free : failure F H p t ∉ forcedSet p)
    (keep : agrees p c (log F H p t).tests) :
    let z := failure F H p t
    Alone p T c z ∧ ¬Fault p c z ∧
    ∃ U, FinalWeave.Cube.Core p U ∧ z∉U ∧ ∃ r∈U, r∉T ∧ ¬demand p c r :=
  ⟨held a keep,fun single => free (member.mpr (compulsory single)),
    Cube.Plate.outside_core a.core (held a keep) free⟩

theorem mixed_at {r : Bits}
    (one : Fault (Shore.page A l) C.encode x) (other : Fault (Shore.page A l) D.encode y)
    (read : ∀ w : Bits, w.length=width (Select.packet A l).w →
      Binary.observe G w=(Binary.observe C w || Binary.observe D w))
    (off : r ∉ forcedSet (Shore.page A l)) (bad : ¬demand (Shore.page A l) G.encode r) :
    Borrow.mixed (Select.packet A l) C D r := by
  have valid : Shore.page A l ∈ Shore.dom := NativeSafety.uniformCompactDomain_own A l
  have left : r≠x := by intro h; subst r; exact off (member.mpr (compulsory one))
  have right : r≠y := by intro h; subst r; exact off (member.mpr (compulsory other))
  have miss := mt (Cube.Block.worker A l G r).mpr bad
  have eq := ShoreGuard.reads (Select.packet A l) G (Borrow.output C D Bool.or)
    (fun w h => (congrArg (fun b => b=true) (read w h)).to_iff)
  rw [eq] at miss
  exact (Borrow.new_failure
    ((Cube.Block.worker A l C r).mp ((one.pass valid r).mpr left))
    ((Cube.Block.worker A l D r).mp ((other.pass valid r).mpr right))).mp miss

theorem last_two_mixed (a : Trail.Final F H (Shore.page A l) (t+1) T)
    (free : failure F H (Shore.page A l) t ∉ forcedSet (Shore.page A l))
    (one : Fault (Shore.page A l) C.encode x) (other : Fault (Shore.page A l) D.encode y)
    (read : ∀ w : Bits, w.length=width (Select.packet A l).w →
      Binary.observe G w=(Binary.observe C w || Binary.observe D w))
    (keep : agrees (Shore.page A l) G.encode (log F H (Shore.page A l) t).tests) :
    let z := failure F H (Shore.page A l) t
    let P := Select.packet A l
    z∈T ∧ Borrow.mixed P C D z ∧ ∃ r, r∉T ∧ r≠z ∧
      r.length=Shore.width (Shore.page A l) ∧ Borrow.mixed P C D r := by
  obtain ⟨item,_,U,core,away,r,h,out,bad⟩ := two_faults a free keep
  have optional : r∉forcedSet (Shore.page A l) :=
    fun mem => out ((member.mp mem).2 T a.core)
  exact ⟨item.1,mixed_at one other read free ((terminal a).2.2.1 _ keep),
    r,out,fun eq => away (eq ▸ h),core.typed _ h,mixed_at one other read optional bad⟩

/-- An actual single-fault clock row can also be tested last by removing
    it from T. This changes the chosen order, not the recorded chronology. -/
theorem physical_last (core : FinalWeave.Cube.Core p T) (one : Fault p c x) :
    x∈T ∧ agrees p c (T.erase x).toList ∧ ¬repair p (T.erase x).toList x := by
  refine ⟨(compulsory one).2 T core,⟨one.1,?_⟩,?_⟩
  · intro r m
    obtain ⟨diff,inside⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp m)
    exact Classical.byContradiction (fun bad => diff ((one.2.2 _ (core.typed _ inside)).mp bad))
  rintro ⟨d,fee,pass⟩
  refine core.whole ⟨d,fee,fun r m => pass r ?_⟩
  by_cases eq : r=x
  · exact List.mem_cons.mpr (.inl eq)
  exact List.mem_cons_of_mem _ (Finset.mem_toList.mpr
    (Finset.mem_erase.mpr ⟨eq,Finset.mem_toList.mp m⟩))

end
end FinalWeave.LastStep
#print axioms FinalWeave.LastStep.held
#print axioms FinalWeave.LastStep.two_faults
#print axioms FinalWeave.LastStep.mixed_at
#print axioms FinalWeave.LastStep.last_two_mixed
#print axioms FinalWeave.LastStep.physical_last
