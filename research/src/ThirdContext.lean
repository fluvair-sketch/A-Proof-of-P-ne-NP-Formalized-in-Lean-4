import ThirdWitness
import ThirdMobius
import ThirdDynamic

/-! All old level-two panel reports and profile trials agree on
the four boards. At the actual native step a new read can still
separate them. Their equality of visible histories is evaluated
with a single program, elapsed time, and source per run. -/
namespace Elevator.Third
open Complexity Complexity.SAT BarrierRoundTrip FixedTests SecondExchange
open scoped Classical
noncomputable section
variable {n j : ℕ} {M : TM n}

theorem same_reports (b s c t : Bool) : Screen.reports (Y b s) (Y c t) := by
  have valid (d u : Bool) (a : Bits) : Static.valid (Y d u) a ↔ a.length=2 :=
    ⟨fun p => ((Screen.shape d (sample u)).2 a).mp p.1,fun p => ((legal d u).2 a p).1⟩
  refine ⟨(length _ _).trans (length _ _).symm,
    fun a => (valid _ _ a).trans (valid _ _ a).symm,?_,
    fun _ _ _ _ l h g => iff_of_false (Screen.misses _ _ l h g) (Screen.misses _ _ l h g)⟩
  intro a p i l
  have len := (valid _ _ _).mp p
  have left := Static.radius Static.first (Screen.source b (sample s)) 2 a len i
  have right := Static.radius Static.first (Screen.source c (sample t)) 2 a len l
  have lengths : (Static.formula (Screen.source b (sample s)) 2).encode.length =
      (Static.formula (Screen.source c (sample t)) 2).encode.length := by
    have e := (length b s).trans (length c t).symm
    simp only [Y,Screen.board,Static.pack,pair_length] at e
    omega
  have same : Static.exponent (Screen.source b (sample s)) 2 =
      Static.exponent (Screen.source c (sample t)) 2 := by
    have e := Static.power (Screen.source b (sample s)) 2
    rw [lengths,Static.power] at e
    unfold Static.exponent
    exact congrArg (fun x : ℕ => x+2) (le_antisymm
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e.symm.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e.le))
  rw [←same] at right
  unfold Y Screen.board
  rw [Static.base_pack,Static.base_pack]
  unfold obs wire
  refine PowerCone.paired_of_first _ _ _ _ ?_ (Nat.add_right_cancel (left.trans right.symm)) _ left
  have first (g : CNF) (z : Bits) :
      (pair (pair (CNF.encode (Lift.unitClause 0 :: g)) []) z)[0]?=some true := by
    simp only [CNF.encode_cons,Lift.unitClause,Clause.encode_cons',List.cons_append,pair_cons_eq]
    rfl
  simp only [packed,Static.root,Screen.fixed,Screen.front,Pinned.units,List.cons_append,List.nil_append,first]

theorem pre (hit : arrival M anchor 633 j) (b : Bool) (φ : CNF) :
    samePast M anchor (Screen.board b φ) j ∧ arrival M (Screen.board b φ) 633 j :=
  same_arrival hit (pre633 _ _ _ _)

theorem cut (hit : arrival M anchor 633 j) (b c : Bool) (φ ψ : CNF) :
    (samePast M (Screen.board b φ) (Screen.board c ψ) (j+1) ↔ b=c) ∧
    read M (Screen.board b φ) j=Γ.ofBool b := by
  have f := (pre hit b φ).2
  have eq := one_step 633 f (pre633 b c φ ψ)
  rw [bit633,bit633] at eq
  refine ⟨eq.trans ?_,by rw [read_at,f.1,bit633]⟩
  cases b <;> cases c <;> decide

/-- Even for a machine correct on only the four inputs, its
first 633-history on the 1-branch is shared by a full hard family.
Arbitrary later reads of the original word are still allowed. -/
theorem residual (ok : CorrectOnFour M) :
    ∃ j, arrival M anchor 633 j ∧
      ∀ z : Bits, let y := Screen.printed true z; samePast M anchor y (j+1) ∧
        localPart (run M anchor (j+1))=localPart (run M y (j+1)) ∧
        (y∉Circuit.closed ↔ z∈SAT.language) := by
  obtain ⟨t,_,p,_⟩ := forced_events ok
  refine ⟨t,p,fun z => ?_⟩
  have same : samePast M anchor (Screen.printed true z) (t+1) :=
    (cut p true true (sample true) (Screen.base z)).1.mpr rfl
  exact ⟨same,local_eq M same,(Screen.observation z).2.2.2.2⟩

/-- At that instant all published lengths are equal in the two
counterfactuals here. A judgment from post-read local state alone
fails on one of the pair, even for an unbounded Boolean decoder. -/
theorem premature (hit : arrival M anchor 633 j)
    (D : Local n M.Q → Bool) :
    ∃ s : Bool,
      ¬(D (localPart (run M (Y true s) (j+1)))=true ↔ Y true s∈Circuit.closed) := by
  by_contra! all
  have x := all true
  have y := all false
  have same := local_eq M ((intersection _ _ _ _).mp ((first_closure hit true false).2.mpr rfl))
  have l : D (localPart (run M anchor (j+1)))=true :=
    (congrArg D same).trans (y.mpr three.2.2.2.2)
  exact three.1 (x.mp l)

end
end Elevator.Third
#print axioms Elevator.Third.same_reports
#print axioms Elevator.Third.cut
#print axioms Elevator.Third.residual
#print axioms Elevator.Third.premature
