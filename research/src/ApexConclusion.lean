import ApexDelivery
import ApexFamily

/-! What is forced by the original slots, and what can change
when the prover changes the expansion. Both programs are fixed
uniformly in advance. The first sign is kept fixed in the
comparison sharing 39 exactly identical positive tickets. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical ContinuousMap
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def all_written (z : Bits) :=
  (∀ p q, emit p q z∈ThreeSAT.language ∧ Overall.compress (emit p q z)=z ∧
    (emit p q z).length=(emit false false z).length ∧
    (∀ b, ThreeSAT.Witness (emit p q z) (ticket b z)) ∧
    ∀ s h x y l, external p q z s h x y l ↔ address h x y) ∧
  ∀ s t h x y l, occupied true s t h x y l → ∀ q,
    labelled false q z s t h x y l (request39 (pair z (slot s t h x y l)))

theorem shared_delivery (w : Bits) : all_written (Tandem.middle w) := by
  have g : Overall.clean (Tandem.middle w) := (Overall.viable _).mpr (Overall.yes _)
  exact ⟨fun p q => ⟨(success p q _).mpr g,returns p q _,equal_size _ _ _ _ _,works g p q,
    fun _ _ _ _ _ => same_output g⟩,fun _ _ _ _ _ _ k q => all_39 g k q⟩

def separation (z : Bits) :=
  (¬based (projected false false z false) (projected false false z true)) ∧
  projected false true z false=projected false true z true ∧
  Nonempty (↥(sectionAt false false z true) ≃ₕ Ring) ∧
  canFill false false z false ∧ canFill false true z false ∧ canFill false true z true ∧
  ∀ s t h x y l, observes false true z s t h x y l ∧ ¬observes false false z s t h x y l ↔
      s=true ∧ t=true ∧ h=true ∧ x=false ∧ y=false ∧ l=true

theorem contrast (g : Overall.clean z) (k : ¬Tandem.test z) : separation z := by
  have d : parity false false z true false false true=true :=
    (raw_parity g).mpr ⟨rfl,rfl,rfl,rfl,rfl,k⟩
  refine ⟨no_map g d,(seen g).mpr ?_,(topology g false false true).2.2 ?_,
    (point g).mpr (.inl rfl),(point g).mpr (.inl rfl),(point g).mpr (.inr (.inl rfl)),?_⟩
  · rw [Bool.eq_false_iff,ne_eq,raw_parity g];simp
  · rw [point g];simp [k]
  intro s t h x y l
  simp [delta g,k]

theorem fixed_programs :
    (∀ p q, emit p q∈FP) ∧ (∀ b, ticket b∈FP) ∧ request39∈FP ∧
    ∀ n, ∃ z : Bits, n≤z.length ∧ Elevator.Middle.asks z ∧ all_written z ∧ separation z := by
  refine ⟨fast,cheap_ticket,actual_program,fun n => ?_⟩
  obtain ⟨g,v,u,h⟩ := data n false
  exact ⟨sample n false,by omega,v,shared_delivery _,contrast g
    (fun t => Bool.false_ne_true (h.mp t))⟩

theorem conditional (eq : P=NP) :
    language∈P ∧ (∃ R∈FP, promised R) ∧
      ∀ n, ∃ z : Bits, n≤z.length ∧ Elevator.Middle.asks z ∧ all_written z ∧ separation z :=
  ⟨equivalent_P.mpr eq,exact_search.mpr eq,fixed_programs.2.2.2⟩

end
end KnotRoundTrip.Next.Shore.Apex.Gate
