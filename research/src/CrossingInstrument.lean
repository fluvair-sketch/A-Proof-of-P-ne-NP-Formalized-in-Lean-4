import CrossingQuery
import HolonomyObstruction

/-! Two public observation instruments with different quantifiers. The inner instrument is unconditional and detects a code passing all original rows. The outer instrument needs a polynomial uniform counter-row selector. The only argument to every second printer is its current P board. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open BarrierRoundTrip
open AnyTicket.Quartet
open AnyTicket.Quartet.Holonomy (Connection obstruction flat)
variable {F G R : Bits → Bits}
def expanded (z : Bits) := payload true z
def blocks (z : Bits) := obstruction (expanded z)
def coherent (z : Bits) :=
  ∃ (F : AnyTicket.Quartet.Family) (_ : Local (expanded z) F) (C : Connection (expanded z) F),
    ∀ U, flat C U
def shown (z : Bits) := Fourth.parity z true false false true=true
def Board (z : Bits) :=
  Elevator.Middle.asks z ∧
    (blocks z ↔ shown z) ∧ (blocks z ↔ Fourth.slots z true=19) ∧
    (coherent z ↔ ¬blocks z) ∧
    (∀ i : ℤ, i≠0 → (blocks z ↔ Fourth.extensionAt z true i)) ∧
    (∃ S, Local (expanded z) S ∧ Nonempty (Connection (expanded z) S)) ∧
    ∃ A, Local (expanded z) A ∧ AnyTicket.Flat.clears A

theorem full_board (x : Bits) : Board (Fourth.middle x) := by
  obtain ⟨h,l,v,_⟩ := Holonomy.same_input x
  obtain ⟨F,q,_,c⟩ := Holonomy.accessible (expanded (Fourth.middle x))
  have d : coherent (Fourth.middle x) ↔ ¬blocks (Fourth.middle x) := by
    rw [coherent,blocks,(Holonomy.criterion _).2,(Holonomy.criterion _).1,not_not]
  exact ⟨Fourth.asked x,h,l,d,v,⟨F,q,c⟩,AnyTicket.Flat.table _,AnyTicket.Flat.all_at_once _⟩
theorem flip (x : Bits) : blocks (Fourth.middle x) ↔ x∉SAT.language :=
  (Holonomy.same_input x).1.trans (Fourth.pin_slot x)
theorem printers :
    expanded∈FP ∧ (fun z => AnyTicket.middle (expanded z))∈FP ∧
    (∀ d, AnyTicket.new d∈FP) := ⟨payload_fp true,printed_fp true,AnyTicket.new_fp⟩

def individual (F : Bits → Bits) :=
  F∈FP ∧ (∀ x, Board (F x)) ∧ ∀ p c, blocks (F (pair p c)) ↔ Full p c
def aggregate (G : Bits → Bits) :=
  G∈FP ∧ (∀ x, Board (G x)) ∧ ∀ x, blocks (G x) ↔ x∉problem

/-- Compile the existential *failure* of the old row test, without using P=NP. -/
theorem inner : ∃ F, individual F := by
  obtain ⟨q,h⟩ := Shore.contract
  let A := polyExistsLang q Shore.bodyᶜ
  have v : A∈Complexity.NP := exists_bound q (P_compl h.cheap)
  obtain ⟨f,g,r⟩ := SAT.NPHard_language A v
  refine ⟨Fourth.middle ∘ f,mem_FP_comp g Fourth.first_fp,fun x => full_board _,fun p c => ?_⟩
  rw [Function.comp_apply,flip,←r,Full,←Coast.packet h]
  simp only [A,mem_polyExistsLang,not_exists,not_and,Pass]

theorem outer (p : R∈FP) (s : contest R) : ∃ G, aggregate G := by
  obtain ⟨f,g,r⟩ := reduces p s
  exact ⟨Fourth.middle ∘ f,mem_FP_comp g Fourth.first_fp,fun x => full_board _,
    fun x => (flip (f x)).trans (not_congr (r x).symm)⟩

theorem old_Q (h : individual F) (p : Bits) :
    p∈Shore.Q ↔ ∃ c : Bits, c.length≤p.length^3 ∧ blocks (F (pair p c)) := by
  rw [Shore.original]
  simp_rw [h.2.2]
  exact ⟨fun ⟨k,c,l,v⟩ => ⟨c,l,k,v⟩,fun ⟨c,l,k,v⟩ => ⟨k,c,l,v⟩⟩

theorem dual (h : individual F) (q : aggregate G) (M : TM j) (x : Bits) (t b : ℕ) :
    blocks (G (question (state M x t) b)) ↔
    ∀ y : Bits, y.length=x.length → Elevator.Third.samePast M x y t →
      ∀ c : Bits, c.length≤b → coherent (F (pair y c)) := by
  rw [q.2.2, spectrum]
  have a (p c : Bits) : coherent (F (pair p c)) ↔ ¬Full p c :=
    (h.2.1 (pair p c)).2.2.2.1.trans (not_congr (h.2.2 p c))
  simp_rw [a]
  unfold feasible
  constructor
  · intro n y u s c l g
    exact n ⟨y,u,s,c,g,l⟩
  rintro d ⟨y,u,s,c,g,l⟩
  exact d _ u s _ l g

end
end KnotRoundTrip.Next.Crossing
