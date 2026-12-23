import ThirdWindow

/-! Scope of the cut. For a promise consisting of legal boards,
changing a trailing address bit to zero is inadmissible. For a
total decider for the language, the resulting malformed input
has to be rejected. Keep these two tests completely separate. -/
namespace Elevator.Third.Domain
open Complexity Complexity.SAT BarrierRoundTrip Tail Window
open scoped Classical
noncomputable section
variable {n j p : ℕ} {M : TM n} {f : CNF}

def broken (f : CNF) := pair (old (π0 f) (Tail.room f)).encode [true,false]

theorem malformed (f : CNF) :
    widthTwo (broken f) ∧ (broken f).length=(base f).length ∧
    agrees (base f) (broken f) (base f).length ∧
    (∀ a, ¬Static.valid (broken f) a) ∧ broken f∉Circuit.closed := by
  let z := (old (π0 f) (Tail.room f)).encode
  have bad (a : Bits) : ¬Static.valid (broken f) a := by
    intro v
    have e := v.1
    rw [broken,pairFst_pair] at e
    have s := (pair_inj e).2
    have len : a.length=2 := by simpa using congrArg List.length s
    rw [len] at s
    exact (by decide : List.replicate 2 true≠[true,false]) s
  refine ⟨?_,?_,?_,bad,fun ⟨a,h⟩ => bad a h.1⟩
  · rw [widthTwo,broken,pairSnd_pair];rfl
  · rw [original,Tail.pairWord,broken,pair_length,pair_length];rfl
  · rw [original,Tail.pairWord,broken]
    change agrees (pair z [true,true]) (pair z [true,false]) (pair z [true,true]).length
    have a : pair z [true,true]=(delimit z++[true])++[true] := by
      rw [pair,List.append_assoc];rfl
    have b : pair z [true,false]=(delimit z++[true])++[false] := by
      rw [pair,List.append_assoc];rfl
    exact common a b (by simp only [a,List.length_append,List.length_cons,List.length_nil])

theorem raw_yes (no : ¬f.Satisfiable) :
    Depth.depth widthTwo Circuit.closed (base f)=(base f).length := by
  have h := malformed f
  have low := (size_gap f).1
  refine le_antisymm (Depth.size _ _ _) ?_
  have g : (base f).length-1<Depth.depth widthTwo Circuit.closed (base f) := by
    rw [←Depth.criterion,show (base f).length-1+1=(base f).length by omega]
    exact ⟨broken f,⟨h.1,h.2.1,fun e => h.2.2.2.2
      (e.mp ((Screen.language _ _).mpr fun v => no v.2))⟩,h.2.2.1⟩
  omega

theorem raw_no (sat : f.Satisfiable) :
    Depth.depth widthTwo Circuit.closed (base f)=cut f := by
  have hi : Depth.resolved widthTwo Circuit.closed (base f) (cut f) := by
    rintro y ⟨w,l,d⟩ a
    exact d (iff_of_false (closed_no sat) (cutoff sat w l a))
  have lo : cut f-1 < Depth.depth widthTwo Circuit.closed (base f) := by
    have v := other_rival sat
    have big := beyond f
    rw [←Depth.criterion,show cut f-1+1=cut f by omega]
    exact ⟨_,⟨v.1.1,v.2⟩,(bounds f).2.2.1⟩
  exact le_antisymm (Nat.find_min' _ hi) (by omega)

theorem comparison (M : TM n) (f : CNF) (hit : arrival M (base f) (cut f) j) :
    ¬Depth.net regular Circuit.closed (base f) M j ∧
    (Depth.net widthTwo Circuit.closed (base f) M j ↔ ¬f.Satisfiable) := by
  rw [Depth.at_gate _ _ _ _ hit,Depth.at_gate _ _ _ _ hit]
  have ⟨bodyLen,l⟩ := size_gap f
  by_cases sat : f.Satisfiable
  · rw [threshold sat,raw_no sat]
    exact ⟨lt_irrefl _,iff_of_false (lt_irrefl _) (not_not.mpr sat)⟩
  · rw [raw_yes sat]
    have t := early sat
    exact ⟨by omega,iff_of_true (by omega) sat⟩

/-- One actual transition, without any post-halt padding. The
malformed rival is used only to force reading on a global decider. -/
theorem through (ok : History.Correct M Circuit.closed) (f : CNF)
    (hp : 0<p) (le : p≤cut f) :
    ∃! j, arrival M (base f) p j ∧ ¬M.halted (run M (base f) j) := by
  have witness : ∃ (y : Bits) (a b : Bool), agrees (base f) y p ∧
      Verdict M (base f) a ∧ Verdict M y b ∧ a≠b := by
    by_cases sat : f.Satisfiable
    · exact ⟨other f,false,true,(fun i lt => (bounds f).2.2.1 i (lt.trans_le le)),
        outcome ok (iff_of_false (closed_no sat) Bool.false_ne_true),
        outcome ok (iff_of_true (yes f) rfl),by decide⟩
    · have yes1 : base f∈Circuit.closed := (Screen.language _ _).mpr fun v => sat v.2
      have l := (bounds f).1
      exact ⟨broken f,true,false,(fun i lt => (malformed f).2.2.1 i (by omega)),
        outcome ok (iff_of_true yes1 rfl),
        outcome ok (iff_of_false (malformed f).2.2.2.2 Bool.false_ne_true),by decide⟩
  obtain ⟨y,a,b,s,x,y',d⟩ := witness
  obtain ⟨t,h,u⟩ := forced hp s x y' d
  exact ⟨t,⟨h,needs_more (same_arrival h s).1 x y' d⟩,fun t e => u t e.1⟩

theorem mandatory (ok : History.Correct M Circuit.closed) (f : CNF)
    (range : interval (base f) p) :
    ∃! j, arrival M (base f) p j ∧
      M.reachesIn j (M.initCfg (base f)) (run M (base f) j) ∧
      M.step (run M (base f) j)=some (run M (base f) (j+1)) ∧
      (Depth.net regular Circuit.closed (base f) M j ↔ f.Satisfiable) := by
  have b := (bounds f).1
  obtain ⟨l,h⟩ := range
  obtain ⟨j,⟨hit,go⟩,_⟩ := through ok f ((long f).2.1.trans_le l) (by omega)
  obtain ⟨r,step,_⟩ := on_time M _ _ go
  exact ⟨j,⟨hit,r,step,crossing hit ⟨l,h⟩⟩,fun _ e => once e.1 hit⟩

end
end Elevator.Third.Domain
#print axioms Elevator.Third.Domain.comparison
#print axioms Elevator.Third.Domain.mandatory
