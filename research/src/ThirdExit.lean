import ThirdChoice
import ThirdCover

/-! Strength of the proposed implication, with the universal and
existential machine quantifiers explicit. No assumption of a solution
of the open problem or of a historical native guard. -/
namespace CoastlineQ.Cross
open Complexity Elevator Elevator.Third
open scoped Classical
noncomputable section
variable {dom body : Language} {width : Bits → ℕ} {q : Polynomial ℕ}
  {f : Bits → Bits} {p : Bits}

/-- The solver answers every input, including inputs not issued
by this packet. All its short candidates lose their last legal
opposite continuation. Every read uses the actual complete history. -/
def fullBreak (f : Bits → Bits) (p : Bits) :=
  ∃ (n : ℕ) (D : TM n) (t : Polynomial ℕ),
    D.DecidesInTime Circuit.closed t.eval ∧ allCleared D f p ∧
    ∀ c : Bits, c.length≤p.length^3 →
      let z := panel f p c
      pairCorrect D z ∧ ¬timely D z ∧
      ∀ u v, Wide.port z<u → Wide.port z<v →
        ¬Rejoin.equal D (Tail.base z) (Wide.word z 5) u v

theorem exact_scope (rules : Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (p : Bits) :
    fullBreak f p ↔ P=NP ∧ ¬Original dom width body p := by
  constructor
  · rintro ⟨n,D,t,ok,h,_⟩
    have g := History.correct_of_time ok
    exact ⟨Circuit.fixed_level.2.1.mp (mem_P_iff_decidesInTime_polynomial.mpr ⟨n,D,t,ok⟩),
      mt (original rules p).mp ((both red (reached g _ _)).2.mpr h)⟩
  · rintro ⟨equal,no⟩
    obtain ⟨n,D,t,ok,_⟩ := preserve (Circuit.fixed_level.2.1.mpr equal)
    have h := (both red (sweep D f p)).2.mp (mt (original rules p).mpr no)
    exact ⟨n+1,Cache.machine D,t,ok,h,fun _ _ =>
      ⟨pair_of_global (History.correct_of_time ok) _,avoid D _,fun _ _ => permanent _ _⟩⟩

/-- Under the NO fact provided by a genuine own-packet argument, an
unconditional implication from even this rich form of crossing to a
passing candidate bears the full separation obligation. -/
theorem proposed (rules : Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (no : ¬Original dom width body p) :
    (fullBreak f p → Original dom width body p) ↔ P≠NP := by
  rw [exact_scope rules red]
  exact ⟨fun step eq => no (step ⟨eq,no⟩),fun neq h => (neq h.1).elim⟩

theorem replay (rules : Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (no : ¬Original dom width body p) :
    PNP.ArithmeticTransfer.SourceTransfer ↔
      (fullBreak f p → Original dom width body p) :=
  (Tail.replay.trans Tail.remaining).trans (proposed rules red no).symm

/-- An alternative route to a positive packet without asking all
machines to rejoin. Even with arbitrary permanent caches, a cover by
the SAME code over all 16-bit slices suffices. -/
theorem one_code (rules : Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (same : ∃ c : Bits, c.length≤p.length^3 ∧
      ∀ b : Slices.Label, Slices.holds (panel f p c) b) :
    Original dom width body p :=
  (Slices.packet rules red p).mpr same

/-- A packet of the original row form can be checked for either
outcome after choosing just one reduction, before the machine. -/
theorem endpoints (rules : Rows dom body width q) :
    ∃ f∈FP, CorrectReduction bodyᶜ q f ∧ ∀ p : Bits,
      (Original dom width body p ↔
       ∃ c : Bits, c.length≤p.length^3 ∧ ∀ b, Slices.holds (panel f p c) b) ∧
      (∀ n (D : TM n), History.Correct D Circuit.closed →
        (¬Original dom width body p ↔ allCleared D f p)) ∧
      (fullBreak f p ↔ P=NP ∧ ¬Original dom width body p) := by
  obtain ⟨g,k,h⟩ := reduce_bad _ (P_compl rules.poly) q
  refine ⟨g,k,h,fun x => ⟨Slices.packet rules h x,fun n D a => ?_,exact_scope rules h x⟩⟩
  rw [original rules]
  exact (both h (reached a _ _)).2

end
end CoastlineQ.Cross
#print axioms CoastlineQ.Cross.exact_scope
#print axioms CoastlineQ.Cross.replay
#print axioms CoastlineQ.Cross.endpoints
