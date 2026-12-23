import ThirdMain
import Complexitylib.Classes.P.FinsetDomain

/-! Fixed-packet quantifier exchange for the native Q row checker.
A row selector may inspect the entire emitted candidate. Its program
may depend on the packet, and has NO uniform bound on description size.
The guarded candidate retains the original cubic bit budget. -/

namespace CoastlineQ.Exchange
open Complexity Complexity.TM Complexity.CircuitCode
open Elevator.Third CoastlineQ.NativeJoin
open scoped Classical
noncomputable section

def Proper (n k : ℕ) (pick : Bits → Bits) :=
  ∀ c : Bits, c.length ≤ n → (pick c).length = k

/-- An adaptive reply to a code is essential. The outer selector is
a function on the finite candidate set, extended by [] off that set. -/
theorem swap (n k : ℕ) (allowed : Bits → Prop) (check : Bits → Bits → Prop) :
    (∃ c : Bits, c.length ≤ n ∧ allowed c ∧
      ∀ r : Bits, r.length = k → check c r) ↔
    (∀ pick : Bits → Bits, pick ∈ FP → Proper n k pick →
      ∃ c : Bits, c.length ≤ n ∧ allowed c ∧ check c (pick c)) := by
  constructor
  · rintro ⟨c,b,h,v⟩ pick _ law
    exact ⟨c,b,h,v _ (law c b)⟩
  · intro resp
    by_contra none
    have bad : ∀ c : Bits, ∃ r : Bits, r.length = k ∧
        (c.length ≤ n → allowed c → ¬check c r) := by
      intro c
      by_cases ok : c.length ≤ n ∧ allowed c
      · have ex : ∃ r : Bits, r.length = k ∧ ¬check c r := by
          by_contra no
          exact none ⟨c,ok.1,ok.2,fun r hr => by
            by_contra nc
            exact no ⟨r,hr,nc⟩⟩
        obtain ⟨r,h,v⟩ := ex
        exact ⟨r,h,fun _ _ => v⟩
      · exact ⟨List.replicate k false,List.length_replicate,fun b h => (ok ⟨b,h⟩).elim⟩
    choose g hg using bad
    let S := keySet n (fun _ => True)
    let pick := fun c => if c ∈ S then g c else []
    have eq (c : Bits) (b : c.length ≤ n) : pick c = g c :=
      if_pos (mem_keySet.mpr ⟨b,trivial⟩)
    have law : Proper n k pick := by
      intro c b
      rw [eq c b]
      exact (hg c).1
    obtain ⟨c,b,h,v⟩ := resp pick (ite_mem_finset_mem_FP g S) law
    rw [eq c b] at v
    exact (hg c).2 b h v

theorem packet (dom body : Language) (width : Bits → ℕ) (p : Bits) :
    Original dom width body p ↔
    p ∈ dom ∧ ∀ pick : Bits → Bits, pick ∈ FP → Proper (p.length^3) (width p) pick →
      ∃ c : Bits, c.length ≤ p.length^3 ∧ pair (pair p c) (pick c) ∈ body := by
  simpa only [Original, true_and] using
    (and_congr_right (a := p ∈ dom) fun _ =>
      swap (p.length^3) (width p) (fun _ => True)
        (fun c r => pair (pair p c) r ∈ body))

/-- A sufficient, not necessary, game for the project's seven added gates.
The challenger receives the final bit string, not the upstream gate table.
The same packet, checking interface, machine and initial configuration
are fixed before selecting the challenge. -/
theorem seven {dom body : Language} {width : Bits → ℕ} {p : Bits}
    {D : TMDesc} {w d : ℕ} {start : Cfg 1 D.toTM.Q} {state : ℕ → Option D.toTM.Q}
    (link : Bridge.Link dom body width p D w d start state)
    (answer : ∀ pick : Bits → Bits, pick ∈ FP → Proper (p.length^3) (width p) pick →
      ∃ (C : RawCircuit) (h g : ℕ) (on : Stage D.toTM.Q),
        Layout D w C h g on ∧ Core D.toTM start d (arm D w C h) on ∧
        C.encode.length+81*w+6*C.length+h+g+108 ≤ p.length^3 ∧
        ¬Bridge.fault D w d start state C h on (pick (finish C w h g).encode)) :
    Original dom width body p := by
  refine (packet dom body width p).mpr ⟨link.legal,?_⟩
  intro pick fp law
  obtain ⟨C,h,g,on,layout,core,budget,safe⟩ := answer pick fp law
  have cap : (finish C w h g).encode.length ≤ p.length^3 := by rw [cost]; exact budget
  refine ⟨_,cap,?_⟩
  by_contra miss
  exact safe ((Bridge.exact_failure link layout core budget _ (law _ cap)).mp miss)

/-- Allowing a different choice after seeing a single fixed row can fail. -/
theorem fixed_row_counterexample :
    (∀ r : Bool, ∃ c : Bool, c ≠ r) ∧
    ¬ (∃ c : Bool, ∀ r : Bool, c ≠ r) := by
  constructor
  · intro r
    exact ⟨!r, by cases r <;> decide⟩
  · rintro ⟨c,h⟩
    exact h c rfl

end
end CoastlineQ.Exchange

#print axioms CoastlineQ.Exchange.swap
#print axioms CoastlineQ.Exchange.packet
#print axioms CoastlineQ.Exchange.seven
#print axioms CoastlineQ.Exchange.fixed_row_counterexample
