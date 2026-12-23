import ThirdTerminal
import HierarchyCollapse

/-!
The original row contract, with the checker supplied as a parameter.
No identification of the private archive's machine with this machine is assumed.
Input p is the short packet, NOT the length of the generated screen.
-/
namespace CoastlineQ
open Complexity Elevator.Third Elevator.Third.Tail BarrierRoundTrip
open scoped Classical
noncomputable section

def Pass (bad : Language) (q : Polynomial ℕ) (p c : Bits) : Prop :=
  ∀ r : Bits, r.length ≤ q.eval (pair p c).length → pair (pair p c) r ∉ bad

def Target (bad : Language) (q : Polynomial ℕ) (p : Bits) : Prop :=
  ∃ c : Bits, c.length ≤ p.length^3 ∧ Pass bad q p c

def panel (f : Bits → Bits) (p c : Bits) := Elevator.Screen.base (f (pair p c))

def CorrectReduction (bad : Language) (q : Polynomial ℕ) (f : Bits → Bits) :=
  ∀ p c, (panel f p c).Satisfiable ↔ ¬Pass bad q p c

theorem reduce_bad (bad : Language) (h : bad ∈ P) (q : Polynomial ℕ) :
    ∃ f ∈ FP, CorrectReduction bad q f := by
  obtain ⟨f,fp,ok⟩ := SAT.NPHard_language (polyExistsLang q bad) (exists_bound q h)
  refine ⟨f,fp,fun p c => ?_⟩
  rw [panel,Elevator.Screen.holds,← ok]
  simp [Pass,mem_polyExistsLang]

variable {bad : Language} {q : Polynomial ℕ} {f : Bits → Bits}

theorem exact_row (h : CorrectReduction bad q f) (p c : Bits) :
    let z := panel f p c
    (other z).length=(base z).length ∧
    other z ∈ Elevator.Circuit.closed ∧
    base z ∉ cheap ∧ other z ∈ cheap ∧
    (base z ∈ Elevator.Circuit.closed ↔ Pass bad q p c) ∧
    (¬Pass bad q p c → Depth.depth regular Elevator.Circuit.closed (base z)=(base z).length-63) := by
  let z := panel f p c
  refine ⟨(bounds z).2.1,yes z,(bits z).1,(bits z).2,?_,fun v => exact_size ((h p c).mpr v)⟩
  have a := (ambiguity z).1
  rw [iff_true_intro (yes z),iff_true] at a
  exact a.trans ((not_congr (h p c)).trans not_not)

-- The cheap test always separates the two presentations. Its *mistake*
-- on the main board, not its ability to see the bit, witnesses passage.
theorem paid_witness (h : CorrectReduction bad q f) (p : Bits) :
    Target bad q p ↔ ∃ c : Bits, c.length ≤ p.length^3 ∧
      Elevator.Outside.mistake cheap (base (panel f p c)) := by
  unfold Target
  refine exists_congr fun c => and_congr_right fun _ => ?_
  exact ((ambiguity (panel f p c)).2.trans ((not_congr (h p c)).trans not_not)).symm

-- This statement is per candidate. No common witness has been assumed.
theorem all_cuts (h : CorrectReduction bad q f) (p : Bits) (no : ¬Target bad q p)
    {n : ℕ} {M : TM n} (ok : Elevator.History.Correct M Elevator.Circuit.closed) :
    ∀ c : Bits, c.length ≤ p.length^3 → ∃! j, Break M (panel f p c) j := by
  intro c hc
  exact gate ((h p c).mpr (fun pass => no ⟨c,hc,pass⟩)) ok

theorem physical_control (f : Bits → Bits) (p c : Bits) :
    let z := panel f p c
    tape (base z) (cut z)=Γ.one ∧ tape (other z) (cut z)=Γ.zero := by
  exact (bounds (panel f p c)).2.2.2

-- Interface of SingleClockUniformCompactAlternation: exact row length,
-- with off-length rows vacuous and packet validity inside the body.
def Original (dom : Language) (width : Bits → ℕ) (body : Language) (p : Bits) :=
  p ∈ dom ∧ ∃ c : Bits, c.length ≤ p.length^3 ∧
    ∀ r : Bits, r.length = width p → pair (pair p c) r ∈ body

theorem original_bridge (dom body : Language) (width : Bits → ℕ)
    (poly : body ∈ P) (q : Polynomial ℕ) (bound : ∀ p, width p ≤ q.eval p.length)
    (domain : ∀ p c r, pair (pair p c) r ∈ body → p ∈ dom)
    (off : ∀ p c r, p ∈ dom → r.length ≠ width p → pair (pair p c) r ∈ body) :
    ∃ f ∈ FP, ∀ p : Bits,
      (Original dom width body p ↔ ∃ c : Bits, c.length ≤ p.length^3 ∧
        Elevator.Outside.mistake cheap (base (panel f p c))) ∧
      (¬Original dom width body p → ∀ c : Bits, c.length ≤ p.length^3 →
        base (panel f p c) ∉ Elevator.Circuit.closed ∧
        other (panel f p c) ∈ Elevator.Circuit.closed ∧
        ∀ n (M : TM n), Elevator.History.Correct M Elevator.Circuit.closed →
          ∃! j, Break M (panel f p c) j) := by
  obtain ⟨f,fast,h⟩ := reduce_bad _ (P_compl poly) q
  refine ⟨f,fast,fun p => ?_⟩
  have e : Original dom width body p ↔ Target bodyᶜ q p := by
    constructor
    · rintro ⟨inDom,c,short,check⟩
      refine ⟨c,short,fun r _ => not_not.mpr ?_⟩
      by_cases eq : r.length = width p
      · exact check r eq
      · exact off p c r inDom eq
    · rintro ⟨c,short,pass⟩
      have good (r : Bits) (hr : r.length ≤ q.eval (pair p c).length) :
          pair (pair p c) r ∈ body := not_not.mp (pass r hr)
      refine ⟨domain p c [] (good [] (Nat.zero_le _)),c,short,fun r hr => good r ?_⟩
      rw [hr]
      exact (bound p).trans (polynomial_eval_mono_nat q (by rw [pair_length];omega))
  refine ⟨e.trans (paid_witness h p),fun no c hc => ?_⟩
  have neg : ¬Target bodyᶜ q p := mt e.mpr no
  exact ⟨closed_no ((h p c).mpr (fun a => neg ⟨c,hc,a⟩)),yes _,
    fun _ _ ok => all_cuts h p neg ok c hc⟩

end
end CoastlineQ

#print axioms CoastlineQ.reduce_bad
#print axioms CoastlineQ.exact_row
#print axioms CoastlineQ.paid_witness
#print axioms CoastlineQ.all_cuts
#print axioms CoastlineQ.physical_control
#print axioms CoastlineQ.original_bridge
