import CrossingInstrument
import CrossingBlack

/-! On a coherent public board, one finite bit string implements a constant row family and the identity transport on all edges. The constructor sees only the public word. Under collapse it handles all coherent boards at once, even for a uniform collection indexed by every short code. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Complexity.SAT AnyTicket.Quartet
variable {G I D : Bits → Bits} {b : ℕ}

def certifies (z w : Bits) := ThreeSAT.Witness (AnyTicket.text (expanded z)) w
def aligned (z w : Bits) :=
  Local (expanded z) (constant (Assignment.get w)) ∧
  ∃ L : Holonomy.Connection (expanded z) (constant (Assignment.get w)), ∀ U, Holonomy.flat L U
def readerFor (D : Bits → Bits) :=
  D∈FP ∧ ∀ z, coherent z → certifies z (D z) ∧ aligned z (D z)

theorem identity_labels (ok : certifies z c) : aligned z c := by
  have g := AnyTicket.verified ok
  exact ⟨const_local g,Holonomy.arranged (const_glue _ _)⟩

theorem proof_iff : coherent z ↔ ∃ w, certifies z w := by
  rw [coherent,(Holonomy.criterion _).2,←AnyTicket.yes,ThreeSAT.mem_language_iff_witness]
  rfl
theorem choose_all (e : Complexity.P=Complexity.NP) : ∃ D, readerFor D := by
  obtain ⟨R,f,h⟩ := AnyTicket.fast e
  let D := R ∘ AnyTicket.middle ∘ expanded
  refine ⟨D,mem_FP_comp printers.2.1 f,fun z r => ?_⟩
  have p := (Holonomy.criterion _).2.mp r
  have ok : certifies z (D z) := by
    unfold certifies D
    simp only [Function.comp_apply,AnyTicket.genuine p]
    exact h _ ((AnyTicket.yes _).mpr p)
  exact ⟨ok,identity_labels ok⟩

def innerAll (I D : Bits → Bits) (M : TM j) (x : Bits) (t b : ℕ) :=
  ∀ y : Bits, y.length=x.length → Elevator.Third.samePast M x y t →
    ∀ c : Bits, c.length≤b →
      let z := I (pair y c)
      certifies z (D z) ∧ aligned z (D z)
def outerAt (G : Bits → Bits) (M : TM j) (x : Bits) (t b : ℕ) :=
  G (question (state M x t) b)

theorem polarity (h : individual I) (q : aggregate G) (d : readerFor D)
    (M : TM j) (x : Bits) (t b : ℕ) :
    blocks (outerAt G M x t b) ↔ innerAll I D M x t b := by
  rw [outerAt,dual h q]
  exact ⟨fun u y a r c k => d.2 _ (u _ a r _ k),
    fun u y a r c k => proof_iff.mpr ⟨_,(u y a r c k).1⟩⟩

theorem price_signal (f : Full x c) (q : aggregate G) (M : TM j) (t b : ℕ) :
    let z := outerAt G M x t b
    (blocks z ↔ b<price M x t) ∧
    (coherent z ↔ price M x t≤b) ∧
    (shown z ↔ b<price M x t) ∧
    (Fourth.slots z true=19 ↔ b<price M x t) ∧
    ∀ r : ℤ, r≠0 → (Fourth.extensionAt z true r ↔ b<price M x t) := by
  have s := q.2.1 (question (state M x t) b)
  have w : blocks (outerAt G M x t b) ↔ b<price M x t := by
    rw [outerAt,q.2.2,bound f,not_le]
  refine ⟨w,s.2.2.2.1.trans ((not_congr w).trans not_lt),s.2.1.symm.trans w,
    s.2.2.1.symm.trans w,fun r n => (s.2.2.2.2.1 r n).symm.trans w⟩

theorem cannot_merge (h : individual I) (q : aggregate G) (d : readerFor D)
    (M : TM j) (x : Bits) (t b : ℕ) :
    innerAll I D M x t b ↔ ¬coherent (outerAt G M x t b) := by
  rw [←polarity h q d,outerAt,(q.2.1 _).2.2.2.1,not_not]

end
end KnotRoundTrip.Next.Crossing
