import PanelRead
import PanelType
import PanelCapacity

/-! A whole question, including every labelled fibre. The decoder can be an arbitrary function on the entire middle state. The bound is sharp at fixed n and is not a time lower bound. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical ContinuousMap
noncomputable section
variable {n m : ℕ}

open Geo (X)
variable {K : Type}
def response (L : Layout n m) (H : Sheet n) : Sheet n :=
  fun e => decide (¬ContractibleSpace (X L H e true))
theorem answer (L : Layout n m) (H : Sheet n) : response L H=H := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [response,Geo.classify]

theorem distinguish (L : Layout n m) (H G : Sheet n) :
    (∀ e, Nonempty (X L H e true ≃ₕ X L G e true)) ↔ H=G := by
  constructor
  · intro h
    funext e
    obtain ⟨v⟩ := h e
    have g := v.contractibleSpace_iff
    rw [Geo.classify,Geo.classify] at g
    cases f : H e <;> cases t : G e <;> simp_all
  · rintro rfl; exact fun _ => ⟨ContinuousMap.HomotopyEquiv.refl _⟩

def correct (L : Layout n m) (C : CNF → K) (R : K → CNF) :=
  ∀ H, ∃ G, R (C (formula L H))=formula L G ∧
    ∀ e, Nonempty (X L H e true ≃ₕ X L G e true)
theorem unique_return (L : Layout n m) (C : CNF → K) (R : K → CNF) :
    correct L C R ↔ ∀ H, R (C (formula L H))=formula L H := by
  refine ⟨fun h H => ?_,fun h H => ⟨H,h H,(distinguish _ _ _).mpr rfl⟩⟩
  obtain ⟨G,t,a⟩ := h H
  exact t.trans (congrArg (formula L) ((distinguish _ _ _).mp a).symm)

theorem bound (L : Layout n m) {C : CNF → List Bool} {R : List Bool → Sheet n}
    (k : ∀ H, R (C (formula L H))=response L H) :
    ∃ H, n.choose 3≤(C (formula L H)).length := by
  exact variable_length (C:=fun H => C (formula L H)) (D:=R)
    (fun H => (k H).trans (answer _ _))
theorem necessity (L : Layout n m) {C : CNF → List Bool} {R : List Bool → CNF}
    (k : correct L C R) : ∃ H, n.choose 3≤(C (formula L H)).length := by
  refine bound L (R:=fun z => content n (R z)) ?_
  intro H
  simp only [(unique_return _ _ _).mp k H,round,answer]

theorem both (L : Layout n m) :
    correct L (content n) (formula L) ∧
    (∀ H G, Overall.compress (formula L H).encode = Overall.compress (formula L G).encode ∧
      (formula L H).encode.length=(formula L G).encode.length ∧
      (∀ i j a b, Tandem.pairView (formula L H) i j a b ↔
        Tandem.pairView (formula L G) i j a b) ∧
      ((∀ e, Nonempty (X L H e true ≃ₕ X L G e true)) ↔ H=G)) ∧
    ∀ H e, charge L H e false=20 ∧ (charge L H e true=20 ↔ H e=false) ∧
      parity L H e true false false true=H e ∧
      ContractibleSpace (X L H e false) ∧
      (ContractibleSpace (X L H e true) ↔ H e=false) ∧
      (H e=true → Nonempty (X L H e true ≃ₕ Apex.Ring)) := by
  refine ⟨(unique_return _ _ _).mpr (fun H => by rw [round]),fun H G => ?_,fun H e => ?_⟩
  · exact ⟨same_middle L H G,length_eq L H G,binary L H G,distinguish _ _ _⟩
  exact ⟨by simp [amount],by cases a : H e <;> simp [amount,a],
    congrFun (exact_signal L H) e,(Geo.classify _ _ _ _).mpr (by simp),
    by simp [Geo.classify],fun h => Geo.loop h L⟩

end
end KnotRoundTrip.Next.Shore.Panel
