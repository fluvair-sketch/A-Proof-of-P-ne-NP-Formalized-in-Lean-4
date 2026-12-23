import PublicChoice

/-! # The reverse test of Chapter 7, Case IV, on the native prefix query

The solver sees only the original packed query. A separate legal sheet
may witness that this actual program failed. The residual success test is
precisely the old eight-tick mark. Removing an arbitrary fixed finite
verified menu preserves the exact opposed pairs, not only nonemptiness.
-/
namespace CaseIV
open LivePairs CheckedMenu FullExterior OneStream Filter
open scoped Classical
noncomputable section

def counter (f : Program) (q : Query) (w : Word) := Follow.Ext q w ∧ ¬good f q

def residual (S : Finset Program) := {q | yes q ∧ miss S q}

theorem reverse_bit (f : Program) (q : Query) (w : Word) (x : SelfClock.Four) :
    counter f q w ↔ EightWitness.mark {f} q w x := by
  rw [EightWitness.operational];simp [counter,miss,and_comm]

theorem singleton (f : Program) (q : Query) :
    q ∈ residual {f} ↔ ∃ w, counter f q w := by
  constructor
  · rintro ⟨⟨w,h⟩,no⟩;exact ⟨w,h,no f (Finset.mem_singleton_self _)⟩
  · rintro ⟨w,h,no⟩;exact ⟨⟨w,h⟩,by simpa [miss] using no⟩

def oppositeOn (S : Finset Program) (u v : Lift) :=
  same u v ∧ residual S ∈ u ∧ residual S ∉ v

theorem split_iff (S : Finset Program) (u v : Lift) :
    oppositeOn S u v ↔ opposed u v := by
  constructor
  · rintro ⟨e,yesSide,noSide⟩
    have atU : ∀ᶠ q in (u : Filter Query), yes q ∧ miss S q := yesSide
    refine ⟨e,atU.mono (fun _ h => h.1),fun live => noSide ?_⟩
    have none : TimeLimit.hit (fun _ => S) 0 ∉ u := by
      intro h
      obtain ⟨_,a,b⟩ := (atU.and (show ∀ᶠ q in (u : Filter Query), ¬miss S q from h)).exists
      exact b a.2
    have also := mt (TimeLimit.same_clock e (fun _ => S) 0).mpr none
    have reject : (TimeLimit.hit (fun _ => S) 0)ᶜ ∈ v := Ultrafilter.compl_mem_iff_notMem.mpr also
    exact (show ∀ᶠ q in (v : Filter Query), yes q from live).and
      ((show ∀ᶠ q in (v : Filter Query), ¬¬miss S q from reject).mono fun _ h => not_not.mp h)
  · intro h
    refine ⟨h.1,TimeLimit.every_stage h (fun _ => S) 0,fun both => h.2.2 ?_⟩
    exact (show ∀ᶠ q in (v : Filter Query), yes q ∧ miss S q from both).mono fun _ e => e.1

/-- A search algorithm for the residual and a verified finite menu
combine to solve the original task. No exceptional starting pair is assumed. -/
theorem repair_iff (S : Finset Program) :
    (∃ f, ∀ q ∈ residual S, good f q) ↔ ∃ f, solves f := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨a,cover⟩ := dominate S
    refine ⟨merge a f,fun q live => (check _ _ _).mpr ?_⟩
    by_cases ok : good a q
    · exact Or.inl ok
    · exact Or.inr (h q ⟨live,cover _ ok⟩)
  · rintro ⟨f,ok⟩;exact ⟨f,fun q h => ok q h.1⟩

/-- The exact missing quantifier in Case IV. The fact that each residual
has an NP witness predicate is not its nonemptiness. -/
theorem missing : PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ f : Program, ∃ q w, counter f q w := by
  rw [CheckedMenu.r1];apply forall_congr';intro f
  constructor
  · rintro ⟨q,⟨w,e⟩,no⟩;exact ⟨q,w,e,no⟩
  · rintro ⟨q,w,e,no⟩;exact ⟨q,⟨w,e⟩,no⟩

/-- No preassigned finite repair step can change which lifts are opposed. -/
theorem all_times (M : Menus) (u v : Lift) :
    (∀ n, oppositeOn (M n) u v) ↔ opposed u v := by
  simp only [split_iff,forall_const]
end
end CaseIV

#check CaseIV.reverse_bit
#check CaseIV.split_iff
#check CaseIV.repair_iff
#check CaseIV.missing
#check CaseIV.all_times
#print axioms CaseIV.reverse_bit
#print axioms CaseIV.split_iff
#print axioms CaseIV.repair_iff
#print axioms CaseIV.missing
#print axioms CaseIV.all_times
