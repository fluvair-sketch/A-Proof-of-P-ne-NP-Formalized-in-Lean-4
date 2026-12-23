import PacketCut
import ThirdPassage

/-! Direct connection to the existing Q interface. The candidate
budget is the cube of the ORIGINAL packet length throughout. A
nonempty-to-empty change across the last legal cut means that this
candidate fails at least one check. Quantify the same code throughout. -/
namespace CoastlineQ.Cross
open Complexity Elevator Elevator.Third
open scoped Classical
noncomputable section
variable {n : ℕ} {M : TM n} {bad : Language} {q : Polynomial ℕ} {f : Bits → Bits}
variable {p c : Bits} {j : ℕ}

def board (f : Bits → Bits) (p c : Bits) := Tail.base (panel f p c)
def clears (M : TM n) (z : SAT.CNF) (j : ℕ) :=
  Wide.event M z j ∧ Wide.contest Wide.anyAddress M (Tail.base z) j ∧
    ¬Wide.contest Wide.anyAddress M (Tail.base z) (j+1)

/-- A successful code is exactly an early common vote, for any
machine that actually reaches this position. Any late vote will do
on the history after the read. A late vote alone cannot certify Q. -/
theorem pointwise (h : CorrectReduction bad q f)
    (e : Wide.event M (panel f p c) j) :
    (Pass bad q p c ↔ ∃ b, Wide.commonVote M (board f p c) j b) ∧
    (∃ b, Wide.commonVote M (board f p c) (j+1) b) ∧
    (¬Pass bad q p c ↔ clears M (panel f p c) j) ∧
    (Pass bad q p c ↔ Wide.contest Wide.raw M (board f p c) (j+1)) ∧
    (¬Pass bad q p c ↔ ∃ r, r.length≤q.eval (pair p c).length ∧ pair (pair p c) r∈bad) := by
  have s := Wide.status e.1
  have v := Wide.prediction e.1
  have eq : Pass bad q p c ↔ ¬(panel f p c).Satisfiable :=
    not_not.symm.trans (not_congr (h p c).symm)
  refine ⟨eq.trans v.1.symm,v.2,?_,eq.trans s.2.2.symm,?_⟩
  · exact ⟨fun u => ⟨e,s.1.mpr ((h p c).mpr u),s.2.1⟩,fun u => (h p c).mp (s.1.mp u.2.1)⟩
  · simp [Pass]

def preWitness (M : TM n) (f : Bits → Bits) (p : Bits) :=
  ∃ c : Bits, c.length≤p.length^3 ∧ ∃ j, Wide.event M (panel f p c) j ∧
    ∃ b, Wide.commonVote M (board f p c) j b
def allCleared (M : TM n) (f : Bits → Bits) (p : Bits) :=
  ∀ c : Bits, c.length≤p.length^3 → ∃! j, clears M (panel f p c) j
def arrives (M : TM n) (f : Bits → Bits) (p : Bits) :=
  ∀ c : Bits, c.length≤p.length^3 → ∃ j, Wide.event M (panel f p c) j

theorem reached (ok : History.Correct M Circuit.closed) (f : Bits → Bits) (p : Bits) :
    arrives M f p := fun _ _ => (Wide.mandatory ok _).exists
theorem sweep (M : TM n) (f : Bits → Bits) (p : Bits) :
    arrives (Cache.machine M) f p := fun _ _ => ⟨_,Wide.cacheEvent M _⟩

theorem both (h : CorrectReduction bad q f) (a : arrives M f p) :
    (Target bad q p ↔ preWitness M f p) ∧ (¬Target bad q p ↔ allCleared M f p) := by
  constructor
  · constructor
    · rintro ⟨c,l,t⟩
      obtain ⟨j,e⟩ := a c l
      exact ⟨c,l,j,e,(pointwise h e).1.mp t⟩
    · rintro ⟨c,l,j,e,v⟩
      exact ⟨c,l,(pointwise h e).1.mpr v⟩
  · constructor
    · intro no c l
      obtain ⟨j,e⟩ := a c l
      exact ⟨j,(pointwise h e).2.2.1.mp (fun pass => no ⟨c,l,pass⟩),
        fun _ d => once d.1.1 e.1⟩
    · rintro g ⟨c,l,t⟩
      obtain ⟨j,d,_⟩ := g c l
      exact (pointwise h d.1).2.2.1.mpr d t

/-- The short code c below is precisely the candidate from the
physical statement. No search over different packets or rowwise
choice of a new code is used. -/
structure Rows (dom body : Language) (width : Bits → ℕ) (q : Polynomial ℕ) : Prop where
  poly : body∈P
  bound : ∀ p, width p≤q.eval p.length
  domain : ∀ p c r, pair (pair p c) r∈body → p∈dom
  off : ∀ p c r, p∈dom → r.length≠width p → pair (pair p c) r∈body

variable {dom body : Language} {width : Bits → ℕ}

theorem row_iff (rules : Rows dom body width q) (p c : Bits) :
    Pass bodyᶜ q p c ↔ p∈dom ∧ ∀ r : Bits, r.length=width p → pair (pair p c) r∈body := by
  constructor
  · intro pass
    have ok (r : Bits) (l : r.length≤q.eval (pair p c).length) :
        pair (pair p c) r∈body := not_not.mp (pass r l)
    refine ⟨rules.domain p c [] (ok [] (Nat.zero_le _)),fun r e => ok r ?_⟩
    rw [e]
    exact (rules.bound p).trans (polynomial_eval_mono_nat q (by rw [pair_length];omega))
  · rintro ⟨v,g⟩ r _
    exact not_not.mpr (if e : r.length=width p then g r e else rules.off p c r v e)

theorem original (rules : Rows dom body width q) (p : Bits) :
    Original dom width body p ↔ Target bodyᶜ q p := by
  constructor
  · rintro ⟨v,c,l,g⟩;exact ⟨c,l,(row_iff rules p c).mpr ⟨v,g⟩⟩
  · rintro ⟨c,l,g⟩
    obtain ⟨v,w⟩ := (row_iff rules p c).mp g
    exact ⟨v,c,l,w⟩

theorem same_code (rules : Rows dom body width q) (h : CorrectReduction bodyᶜ q f)
    (v : p∈dom) (e : Wide.event M (panel f p c) j) :
    ((∀ r : Bits, r.length=width p → pair (pair p c) r∈body) ↔
      ∃ b, Wide.commonVote M (board f p c) j b) ∧
    (clears M (panel f p c) j ↔
      ∃ r : Bits, r.length=width p ∧ pair (pair p c) r∉body) := by
  have eq := (row_iff rules p c).trans (and_iff_right v)
  refine ⟨eq.symm.trans (pointwise h e).1, (pointwise h e).2.2.1.symm.trans ?_⟩
  rw [eq]
  simp

theorem folded (rules : Rows dom body width q) :
    ∃ f ∈ FP, CorrectReduction bodyᶜ q f ∧ ∀ p : Bits, ∀ n (M : TM n), arrives M f p →
      (Original dom width body p ↔ preWitness M f p) ∧
      (¬Original dom width body p ↔ allCleared M f p) := by
  obtain ⟨r,t,h⟩ := reduce_bad _ (P_compl rules.poly) q
  refine ⟨r,t,h,fun b _ D ready => ?_⟩
  rw [original rules]
  exact both h ready

end
end CoastlineQ.Cross
#print axioms CoastlineQ.Cross.pointwise
#print axioms CoastlineQ.Cross.both
#print axioms CoastlineQ.Cross.same_code
#print axioms CoastlineQ.Cross.folded
