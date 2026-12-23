import ReleaseComplete

/-! Close both legs on the same formula. Under P=NP, one FP program
returns an actual address and one fixed decoder reads its named panel.
Even the weaker demand for some locally valid address on every yes
instance implies P=NP, by a separate SAT slice. -/
namespace BarrierRoundTrip.Static
open Complexity LivePairs FixedTests SecondExchange
open Weave.OddCube (Corner Filling)
open scoped Classical
noncomputable section

def supplies (T : Language) := ∃ f ∈ FP, ∀ y ∈ T, valid y (f y)

theorem sub_scalar : named ⊆ scalar := by
  rintro y ⟨a,ok,sq⟩
  exact ⟨a,ok,(spatial _ _ _ sq).1⟩

theorem sub_free : named ⊆ released := by
  rintro y ⟨a,ok,sq⟩
  exact ⟨a,ok,(Board.packed_iff 2 _).mpr ⟨_,sq⟩⟩

theorem required {T : Language} (sub : named ⊆ T) (give : supplies T) : P = NP := by
  obtain ⟨f,fp,ok⟩ := give
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  have test := valid_fp Release.emit (mem_FP_comp Release.emit fp)
  apply FPPred.mem_P
  apply test.of_iff
  intro z
  exact ⟨(Release.decision_slice z).2 _,fun hit => ok _ (sub ((Release.decision_slice z).1 hit))⟩

theorem choose_signal (eq : P = NP) :
    ∃ f ∈ FP, ∀ y ∈ scalar, valid y (f y) ∧ value (base y) (f y) = 1 := by
  obtain ⟨f,fp,ok⟩ := UniformStack.returned eq K15Code.f Polynomial.X (Polynomial.X+1) public_rules
  rw [scalar_eq]
  exact ⟨f,fp,fun y h => (raw_signal _ _).mp (ok y h).2⟩

theorem choose_named (eq : P = NP) :
    ∃ f ∈ FP, ∀ y ∈ named, valid y (f y) ∧ Square 2 (base y) (main (f y)) := by
  obtain ⟨f,fp,ok⟩ := ReturnSearch.sigma_selector eq Polynomial.X (Polynomial.X+1) check_P
  rw [named_eq]
  refine ⟨f,fp,fun y hit => ?_⟩
  have all (w : W) (cap : w.length ≤ (pair y (f y)).length+1) :=
    (check_pair _ _ _).mp ((ok y hit).2 w (by simpa using cap))
  have v := (all [] (Nat.zero_le _)).1
  have g := v.2.1
  refine ⟨v,⟨fun i => ⟨g.1 i,fun j => ⟨?_,?_⟩⟩,g.2⟩⟩
  · rintro ⟨w,h⟩
    have le : w.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ h.1
    have cap := pairFst_length_le y
    exact ((all w (by rw [pair_length];omega)).2 i j).resolve_right (not_not.mpr h)
  · intro e;subst j;exact ⟨_,v.2.2 i⟩

theorem weak_iff {T : Language} (sub : named ⊆ T) (eqv : T ⊆ {y | ∃ a, valid y a}) :
    supplies T ↔ P = NP := by
  refine ⟨required sub,fun eq => ?_⟩
  let V : Language := {u | valid (pairFst u) (pairSnd u)}
  have easy : V ∈ P := FPPred.mem_P (valid_fp pairFst_mem_FP pairSnd_mem_FP)
  obtain ⟨f,fp,ok⟩ := ReturnSearch.selector eq Polynomial.X easy
  refine ⟨f,fp,fun y hit => ?_⟩
  obtain ⟨a,h⟩ := eqv hit
  have pass : y ∈ polyExistsLang Polynomial.X V :=
    ⟨a,by rw [Polynomial.eval_X];exact bound h,by simpa only
      [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using h⟩
  have yes : pair y (f y) ∈ V := (ok y pass).2
  simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using yes

theorem selection :
    (supplies named ↔ P = NP) ∧ (supplies scalar ↔ P = NP) ∧ (supplies released ↔ P = NP) :=
  ⟨weak_iff (Set.Subset.refl _) (fun _ ⟨a,ok,_⟩ => ⟨a,ok⟩),
    weak_iff sub_scalar (fun _ ⟨a,ok,_⟩ => ⟨a,ok⟩),
    weak_iff sub_free (fun _ ⟨a,ok,_⟩ => ⟨a,ok⟩)⟩

/-- P=NP is exactly the ability to make a uniform round trip of the
specified kind. Both equalities in this statement concern the very same
panel of the very same root, but have different observation budgets. -/
def RoundTrip := ∃ f ∈ FP, ∃ (h : ℕ) (d : KernelReturn.Decoder), 2 < h ∧
  ∀ y ∈ named, let q := base y
               let A := main (f y)
               valid y (f y) ∧ Square 2 q A ∧
               (∀ c, total K15Code.f (readRows q A 2 c) = 0) ∧
               readRows q A h d = truthRow q A ∧ total K15Code.f (readRows q A h d) = 1

theorem roundtrip_iff : RoundTrip ↔ P = NP := by
  constructor
  · rintro ⟨f,fp,_,_,_,h⟩
    exact selection.1.mp ⟨f,fp,fun y mem => (h y mem).1⟩
  · intro eq
    obtain ⟨f,fp,give⟩ := choose_named eq
    obtain ⟨h,d,works⟩ := Observations.uniform_read eq
    have high : 2 < h := by
      have sq := RealBoards.square 0
      apply Observations.must_rise sq d
      rw [Observations.exact_read (fun _ => works _ _)]
      exact (spatial _ _ _ sq).1
    refine ⟨f,fp,h,d,high,fun y mem => ?_⟩
    obtain ⟨ok,sq⟩ := give y mem
    have reads : readRows (base y) (main (f y)) h d = truthRow (base y) (main (f y)) :=
      Observations.exact_read (fun _ => works _ _)
    exact ⟨ok,sq,(spatial _ _ _ sq).2,reads,by
      rw [reads];exact (spatial _ _ _ sq).1⟩

end
end BarrierRoundTrip.Static

#print axioms BarrierRoundTrip.Static.selection
#print axioms BarrierRoundTrip.Static.choose_named
#print axioms BarrierRoundTrip.Static.choose_signal
#print axioms BarrierRoundTrip.Static.roundtrip_iff
