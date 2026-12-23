import ThirdGate

/-! Distinguish the terminal observation from deciding when it
suffices. There is a uniform P test for the designated opposite pairs.
On other static inputs a locally correct reading is not a complete rule. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def lastBit (x : Bits) := Circuit.atBit x (x.length-64)
def cheap : Language := {x | ¬lastBit x=true}

theorem fast : cheap∈P := by
  have h : FPPred (fun x => lastBit x=true) :=
    FPPred.getBit id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.const 64))
  exact FPPred.mem_P h.not

theorem peek (x : Bits) (p : ℕ) (h : x.length=p+63) (lt : 0<p) :
    lastBit x=true ↔ tape x p=Γ.one := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lt)
  rw [lastBit,Circuit.atBit,h,show i.succ+63-64=i by omega,tape,Tape.init_cells_succ,
    List.getElem?_map]
  cases x[i]? with
  | none => decide
  | some a => cases a <;> decide

theorem bits (f : CNF) : base f∉cheap ∧ other f∈cheap := by
  obtain ⟨l,r,_,a,b⟩ := bounds f
  have lt := Nat.zero_lt_of_lt (beyond f)
  exact ⟨fun h => h ((peek _ _ l lt).mpr a),
    fun h => (by decide : Γ.zero≠Γ.one) (b.symm.trans ((peek _ _ (r.trans l) lt).mp h))⟩

def ExactOnPairs (L : Language) := ∀ f : CNF, other f∈L ∧ (f.Satisfiable → base f∉L)
theorem benchmark : ExactOnPairs cheap := fun f => ⟨(bits f).2,fun _ => (bits f).1⟩

theorem ambiguity (f : CNF) :
    ((base f∈Circuit.closed ↔ other f∈Circuit.closed) ↔ ¬f.Satisfiable) ∧
    (Outside.mistake cheap (base f) ↔ ¬f.Satisfiable) := by
  have t : base f∈Circuit.closed ↔ ¬f.Satisfiable := by simp [base,Screen.language]
  simp only [Outside.mistake,(bits f).1,t,yes,iff_true,false_iff,not_not,and_true]

def conflict : Language := {z | ¬(base (Screen.base z)∈Circuit.closed ↔
    other (Screen.base z)∈Circuit.closed)}
theorem activation : conflict=SAT.language ∧ NPComplete conflict := by
  have e : conflict=SAT.language := by
    ext z
    change (¬(base (Screen.base z)∈Circuit.closed ↔ other (Screen.base z)∈Circuit.closed)) ↔ z∈SAT.language
    exact (not_congr (ambiguity _).1).trans (not_not.trans (Screen.holds z))
  exact ⟨e,by rw [e];exact SAT.NPComplete_language⟩

def gap := ∀ L∈P, ExactOnPairs L → ∀ m, ∃ z, let y := base (Screen.base z); m<y.length ∧ y∈Circuit.closed ∧ y∉L

theorem remaining : gap ↔ P≠NP := by
  constructor
  · intro g eq
    have p : ExactOnPairs Circuit.closed := fun f => ⟨yes f,fun sat => closed_no sat⟩
    obtain ⟨z,_,h,bad⟩ := g Circuit.closed (Circuit.fixed_level.2.1.mpr eq) p 0
    exact bad h
  · intro ne L p right m
    by_contra! never
    apply ne
    apply Screen.collapse (Outside.quick p m)
    intro z
    let f := Screen.base z
    change (base f ∈ Outside.patched L m ↔ base f ∈ Circuit.closed)
    by_cases short : (base f).length≤m
    · simp [Outside.patched,short]
    · simp only [Outside.patched,Set.mem_ofPred_eq,ite_eq_right short]
      constructor
      · intro h
        exact (Screen.language true f).mpr fun live => (right f).2 live.2 h
      · exact fun h => Classical.byContradiction fun bad =>
          never z ⟨lt_of_not_ge short,h,bad⟩

theorem replay : PNP.ArithmeticTransfer.SourceTransfer ↔ gap :=
  Positive.Lap.r1_strength.trans remaining.symm

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.fast
#print axioms Elevator.Third.Tail.activation
#print axioms Elevator.Third.Tail.replay
